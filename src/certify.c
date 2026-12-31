#define _POSIX_C_SOURCE 200809L
#include <time.h>
/* Single-thread, whole-component decisions. Distances store 2*hops + path
   parity. Boundaries terminate paths, never bridge two detector components. */
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t byte;
void distances(int n, int radius, const int *off, const int *to,
               const byte *labels, const byte *boundary, byte *dist,
               byte *end) {
  int *queue = malloc((size_t)n * sizeof(int));
  for (int i = 0; i < n; i++) {
    int a = 0, b = 1;
    byte *row = dist + (size_t)i * n;
    memset(row, 255, n);
    row[i] = 0;
    queue[0] = i;
    end[i] = 255;
    while (a < b) {
      int v = queue[a++];
      int next = (row[v] & 254) + 2;
      if (boundary[v] < 2 && next < end[i])
        end[i] = next + ((row[v] ^ boundary[v]) & 1);
      if (next > 2 * radius)
        continue;
      for (int k = off[v]; k < off[v + 1]; k++) {
        int u = to[k];
        if (row[u] != 255)
          continue;
        queue[b++] = u;
        row[u] = next + ((row[v] ^ labels[k]) & 1);
      }
    }
  }
  free(queue);
}
static int root(int *p, int i) {
  while (p[i] != i) {
    p[i] = p[p[i]];
    i = p[i];
  }
  return i;
}
static int certify(int n, const byte *D, const byte *B, const int *v, int size,
                   int t, byte *dp) {
  if (size > 2 * t)
    return 255;
  dp[0] = 0;
  for (unsigned mask = 1; mask < (1u << size); mask++) {
    int a = __builtin_ctz(mask), u = v[a];
    unsigned rem = mask & (mask - 1);
    int best = (B[u] & 254) + (dp[rem] & 254) + ((B[u] ^ dp[rem]) & 1);
    for (unsigned b = rem; b; b &= b - 1) {
      int j = __builtin_ctz(b);
      int edge = D[(size_t)u * n + v[j]];
      int val = dp[rem ^ (1u << j)];
      int cost = (edge & 254) + (val & 254) + ((edge ^ val) & 1);
      if (cost < best)
        best = cost;
    }
    dp[mask] = (best / 2 <= t) ? best : 255;
  }
  return dp[(1u << size) - 1];
}
void rules(int n, int batch, int h, int t, const byte *D, const byte *B,
           const byte *input, byte *res, byte *frame) {
  int width = (n + 7) / 8;
  int *buf = malloc(5u * n * sizeof(int));
  int *v = buf, *p = v + n, *sizes = p + n, *heads = sizes + n,
      *next = heads + n;
  byte *dp = malloc(1u << (2 * t));
  for (int s = 0; s < batch; s++) {
    const byte *x = input + (size_t)width * s;
    byte *out = res + (size_t)width * s;
    memcpy(out, x, width);
    int m = 0, f = 0;
    for (int i = 0; i < width; i++) {
      for (unsigned z = x[i]; z; z &= z - 1) {
        v[m] = 8 * i + __builtin_ctz(z);
        p[m] = m;
        sizes[m] = 0;
        heads[m] = -1;
        m++;
      }
    }
    for (int i = 0; i < m; i++) {
      int u = v[i];
      const byte *row = D + (size_t)u * n;
      for (int j = 0; j < i; j++) {
        int w = v[j];
        if ((row[w] >> 1) <= h) {
          int a = root(p, i), b = root(p, j);
          if (a != b)
            p[b] = a;
        }
      }
    }

    for (int i = 0; i < m; i++) {
      int a = root(p, i);
      next[i] = heads[a];
      heads[a] = i;
      sizes[a]++;
    }
    for (int i = 0; i < m; i++) {
      int size = sizes[i], val = 255;
      if (!size)
        continue;
      if (size > 2 * t)
        continue;
      int small[16], k = 0;
      for (int j = heads[i]; j >= 0; j = next[j])
        small[k++] = v[j];
      val = certify(n, D, B, small, size, t, dp);
      if (val == 255)
        continue;
      f ^= val & 1;
      for (int j = heads[i]; j >= 0; j = next[j])
        out[v[j] >> 3] ^= 1u << (v[j] & 7);
    }
    frame[s] = f;
  }
  free(dp);
  free(buf);
}
static uint64_t stamp(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + ts.tv_nsec;
}
void timed(int n, int batch, int h, int t, const byte *D, const byte *B,
           const byte *input, byte *res, byte *frame, uint64_t *ns) {
  int width = (n + 7) / 8;
  for (int s = 0; s < batch; s++) {
    uint64_t start = stamp();
    rules(n, 1, h, t, D, B, input + (size_t)width * s, res + (size_t)width * s,
          frame + s);
    ns[s] = stamp() - start;
  }
}
