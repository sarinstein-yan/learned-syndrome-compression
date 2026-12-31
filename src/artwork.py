"""Draw the six figures of the paper with Matplotlib and PyVista.

Every function takes evaluated quantities and an output path. All sizes are in
points at the printed scale of a two-column journal page.
"""

import os
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib import font_manager
from matplotlib.lines import Line2D
from matplotlib.patches import Circle, FancyArrowPatch, Polygon, Rectangle
from matplotlib.patheffects import withStroke

WIDTH = 508  # Text width of the journal page

# One color stands for one idea in all figures. Warm colors belong to networks,
# blues to the buffer and the cluster rule, purple to the message that reaches the global decoder.
INK, SLATE, MIST, HAIR = "#20252D", "#566272", "#A9B4C0", "#E2E7EC"
NET, NET_TEXT, NET_PALE = "#E06A1C", "#B34A0B", "#FBE5D5"  # Actions of a predecoder
MESSAGE, MESSAGE_TEXT = "#7B5BB5", "#63429F"
BUFFER, BUFFER_TEXT, BUFFER_PALE = "#4FA3E0", "#2478B6", "#D3E7F7"
RULE, BOTH = "#1B67AE", "#0C3A66"  # The cluster rule, alone and with the buffer
FAULT_A, TEXT_A = "#17A67E", "#0B7657"  # History with logical flip 0, single faults
FAULT_B = "#9C1452"  # History with logical flip 1
TABLE = "#7E8894"
CHECK, OTHER = "#DCE6EF", "#F6F8FA"  # Tiles of the surface code
MODEL = {
    "QAdapt": dict(color="#84481C", marker="o"),
    "Ising-Fast": dict(color="#E3AE00", marker="s"),
    "QuantiSpect": dict(color="#DE82B0", marker="^"),
}
EDGE = {"QAdapt": "#572C0E", "Ising-Fast": "#8F6C00", "QuantiSpect": "#A3477A"}


def fonts():
    """Use Arial for text and Computer Modern for mathematics, as in the paper."""
    folder = os.getenv("FONT_DIR")
    for path in Path(folder).glob("*.ttf") if folder else ():
        font_manager.fontManager.addfont(str(path))
    known = {f.name for f in font_manager.fontManager.ttflist}
    plt.rcParams.update(
        {
            "font.family": [f for f in ("Arial", "Liberation Sans", "DejaVu Sans") if f in known],
            "font.size": 8,
            "mathtext.fontset": "cm",
            "pdf.fonttype": 42,
            "axes.linewidth": 0.6,
            "axes.edgecolor": INK,
            "axes.labelcolor": INK,
            "axes.labelsize": 9,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.axisbelow": True,
            "text.color": INK,
            "xtick.color": INK,
            "ytick.color": INK,
            "xtick.labelsize": 8,
            "ytick.labelsize": 8,
            "xtick.major.width": 0.6,
            "ytick.major.width": 0.6,
            "xtick.major.size": 2.5,
            "ytick.major.size": 2.5,
            "xtick.major.pad": 2.5,
            "ytick.major.pad": 2.5,
            "lines.solid_capstyle": "round",
            "lines.dash_capstyle": "butt",
            "legend.frameon": True,
            "legend.facecolor": "white",
            "legend.edgecolor": "none",
            "legend.framealpha": 0.9,
            "legend.borderpad": 0.15,
            "legend.fontsize": 8,
            "legend.handlelength": 1.6,
            "legend.handletextpad": 0.5,
            "legend.borderaxespad": 0,
            "legend.labelspacing": 0.35,
        }
    )


class Sheet:
    """A page of fixed size with an overlay whose coordinates are points."""

    def __init__(self, height):
        self.height = height
        self.fig = plt.figure(figsize=(WIDTH / 72, height / 72))
        self.ax = self.fig.add_axes([0, 0, 1, 1])
        self.ax.set(xlim=(0, WIDTH), ylim=(0, height))
        self.ax.axis("off")

    def panel(self, x, y, w, h, grid="y", **kw):
        ax = self.fig.add_axes([x / WIDTH, y / self.height, w / WIDTH, h / self.height])
        ax.patch.set_alpha(0)
        if grid:
            ax.grid(axis=grid, color=HAIR, lw=0.6)
        ax.set(**kw)
        return ax

    def text(
        self, x, y, s, size=8, color=INK, ha="center", va="baseline", halo=0, around="white", **kw
    ):
        if halo:
            kw["path_effects"] = [withStroke(linewidth=halo, foreground=around)]
        return self.ax.text(x, y, s, size=size, color=color, ha=ha, va=va, zorder=20, **kw)

    def letter(self, x, y, s):
        self.text(x, y, f"({s})", 10, ha="left")

    def line(self, *pts, color=INK, lw=0.8, zorder=3, **kw):
        self.ax.plot(*zip(*pts), color=color, lw=lw, zorder=zorder, **kw)

    def arrow(self, p, q, color=INK, lw=0.9, size=7, zorder=6, **kw):
        style = dict(arrowstyle="-|>,head_length=.55,head_width=.26", mutation_scale=size)
        self.ax.add_patch(
            FancyArrowPatch(
                p, q, color=color, lw=lw, shrinkA=0, shrinkB=0, zorder=zorder, **style, **kw
            )
        )

    def disk(self, x, y, r, face="white", edge=INK, lw=0.8, zorder=8):
        self.ax.add_patch(Circle((x, y), r, fc=face, ec=edge, lw=lw, zorder=zorder))

    def shape(self, pts, face="none", edge="none", lw=0.6, zorder=2, **kw):
        kw.setdefault("joinstyle", "round")
        self.ax.add_patch(Polygon(pts, closed=True, fc=face, ec=edge, lw=lw, zorder=zorder, **kw))

    def event(self, x, y, r=4, face=INK, edge="white", zorder=10):
        self.shape([(x - r, y), (x, y + r), (x + r, y), (x, y - r)], face, edge, 0.7, zorder)

    def save(self, output):
        self.check()
        self.fig.savefig(output, dpi=600)
        plt.close(self.fig)

    def check(self):
        """Report labels that overlap each other or leave the page."""
        self.fig.canvas.draw()
        page = self.fig.bbox
        boxes = []
        for ax in self.fig.axes:
            items = list(ax.texts)
            if ax.axison:
                items += [ax.title, ax.xaxis.label, ax.yaxis.label]
                lo, hi = (np.sort(ax.get_xlim()), np.sort(ax.get_ylim()))
                for axis, (a, b) in ((ax.xaxis, lo), (ax.yaxis, hi)):
                    for tick in axis.get_major_ticks():
                        if a <= tick.get_loc() <= b:
                            items.append(tick.label1)
            if ax.get_legend():
                items += ax.get_legend().get_texts()
            for t in items:
                if t.get_visible() and t.get_text().strip():
                    boxes.append((t.get_text(), t.get_window_extent()))
        for name, b in boxes:
            if b.x0 < page.x0 or b.x1 > page.x1 or b.y0 < page.y0 or b.y1 > page.y1:
                print("  outside the page:", name)
        for (n, a), (m, b) in combinations(boxes, 2):
            if min(a.x1, b.x1) - max(a.x0, b.x0) > 1 and min(a.y1, b.y1) - max(a.y0, b.y0) > 1.5:
                print("  overlap:", repr(n), repr(m))


class Scene:
    """A 3D scene in parallel projection, rendered in place on a sheet."""

    def __init__(self, sheet, x, y, w, h, unit, center, azimuth=-72, elevation=20, dpi=600):
        if sys.platform == "linux" and not os.getenv("DISPLAY"):
            os.environ.setdefault("VTK_DEFAULT_OPENGL_WINDOW", "vtkEGLRenderWindow")
        import pyvista as pv

        self.pv, self.sheet, self.box, self.unit = pv, sheet, (x, y, w, h), unit
        self.center = np.array(center, float)
        a, e = np.radians([azimuth, elevation])
        back = np.array([np.cos(e) * np.cos(a), np.cos(e) * np.sin(a), np.sin(e)])
        self.right = np.cross([0, 0, 1], back)
        self.right /= np.linalg.norm(self.right)
        self.up = np.cross(back, self.right)
        size = [round(v / 72 * dpi) for v in (w, h)]
        self.plot = pv.Plotter(off_screen=True, window_size=size, lighting="none")
        self.plot.set_background("white")
        for d, power in (
            (back + 0.9 * self.up - 0.7 * self.right, 0.75),
            (back - 0.2 * self.up + 0.9 * self.right, 0.3),
        ):
            light = pv.Light(
                position=self.center + 50 * d, focal_point=self.center, intensity=power
            )
            self.plot.add_light(light)
        camera = self.plot.camera
        camera.focal_point = self.center
        camera.position = self.center + 100 * back
        camera.up = (0, 0, 1)
        camera.parallel_projection = True
        camera.parallel_scale = h / 2 / unit
        self.plot.enable_anti_aliasing("ssaa")
        self.plot.enable_depth_peeling(16)

    def at(self, *p):
        """Position of a point of the scene on the sheet."""
        x, y, w, h = self.box
        d = np.array(p, float) - self.center
        return x + w / 2 + self.unit * d @ self.right, y + h / 2 + self.unit * d @ self.up

    def add(self, mesh, color, opacity=1, smooth=True, **kw):
        look = dict(ambient=0.42, diffuse=0.7, specular=0.22, specular_power=24)
        self.plot.add_mesh(
            mesh, color=color, opacity=opacity, smooth_shading=smooth, **{**look, **kw}
        )

    def tube(self, p, q, r, color, opacity=1, **kw):
        self.add(
            self.pv.Tube(pointa=p, pointb=q, radius=r, n_sides=32, capping=True),
            color,
            opacity,
            **kw,
        )

    def tubes(self, segments, r, color, opacity=1, **kw):
        """Many thin tubes in one mesh."""
        pts = np.array([p for s in segments for p in s], float)
        lines = np.array([(2, 2 * i, 2 * i + 1) for i in range(len(segments))]).ravel()
        mesh = self.pv.PolyData(pts, lines=lines).tube(radius=r, n_sides=12)
        self.add(mesh, color, opacity, **kw)

    def dash(self, p, q, r, color, on=0.16, off=0.12):
        p, q = np.array(p, float), np.array(q, float)
        n = max(1, round((np.linalg.norm(q - p) + off) / (on + off)))
        for k in range(n):
            a, b = (
                (k * (on + off)) / (n * (on + off) - off),
                (k * (on + off) + on) / (n * (on + off) - off),
            )
            self.tube(p + a * (q - p), p + b * (q - p), r, color)

    def balls(self, points, r, color, opacity=1, **kw):
        ball = self.pv.Sphere(radius=r, theta_resolution=20, phi_resolution=20)
        self.add(
            self.pv.PolyData(np.array(points, float)).glyph(geom=ball, scale=False, orient=False),
            color,
            opacity,
            **kw,
        )

    def ball(self, p, r, color, opacity=1):
        self.add(
            self.pv.Sphere(radius=r, center=p, theta_resolution=64, phi_resolution=64),
            color,
            opacity,
        )

    def plate(self, points, color, opacity=0.6):
        points = np.array(points, float)
        self.add(
            self.pv.PolyData(points, faces=[len(points), *range(len(points))]),
            color,
            opacity,
            smooth=False,
            specular=0,
            ambient=0.75,
            diffuse=0.3,
        )

    def draw(self):
        image = self.plot.screenshot(transparent_background=True, return_img=True)
        self.plot.close()
        x, y, w, h = self.box
        self.sheet.ax.imshow(
            image, extent=(x, x + w, y, y + h), interpolation="none", aspect="auto", zorder=4
        )
        self.sheet.ax.set(xlim=(0, WIDTH), ylim=(0, self.sheet.height))


def boundary(edges):
    """Detection events of a set of edges."""
    ends = Counter(p for e in edges for p in e)
    return {p for p, n in ends.items() if n % 2}


def figure1(output, rows):
    """Two-stage decoding, a collision of two single faults, and its cost."""
    assert [tuple(r) for r in rows] == [(0, [1, 8, 9], 1, []), (1, [0], 1, [])]
    s = Sheet(284)

    # (a) Record, network, residual and global decoder
    s.letter(0, 273, "a")
    for x, name in (
        (76, "Syndrome record"),
        (190, "Neural predecoder"),
        (304, "Residual"),
        (411, "Global decoder"),
        (486, "Prediction"),
    ):
        s.text(x, 273, name, 9)
    top, pair = [(1, 2.6, 2), (3, 1, 2)], [(1.6, 1.2, 1), (2.6, 1.2, 1)]

    def stack(x, layers, events, ghosts=(), face=INK, unit=18, w=120, h=100, y=164):
        v = Scene(s, x, y, w, h, unit, (2, 2, 1.55 * (layers - 1) / 2))
        for t in range(layers):
            z = 1.55 * t
            v.plate([(0, 0, z), (4, 0, z), (4, 4, z), (0, 4, z)], "#E8EFF6", 0.72)
            grid = [((i, 0, z), (i, 4, z)) for i in range(5)] + [
                ((0, i, z), (4, i, z)) for i in range(5)
            ]
            v.tubes(grid, 0.014, "#9DB0C2")
            v.balls([(i, j, z) for i, j in product(range(5), repeat=2)], 0.055, "#8CA1B5")
        lift = lambda p: (round(p[0]), round(p[1]), 1.55 * p[2])
        for p in ghosts:
            s.event(*v.at(*lift(p)), 3.6, "#D3DAE1", "#8C98A5")
        for p in events:
            s.event(*v.at(*lift(p)), 4, face)
        return v, lift

    v, lift = stack(16, 3, top + pair)
    a, b = map(lift, pair)
    z = a[2]
    v.plate(
        [
            (a[0] - 0.55, a[1] - 0.55, z + 0.02),
            (b[0] + 0.55, a[1] - 0.55, z + 0.02),
            (b[0] + 0.55, a[1] + 0.55, z + 0.02),
            (a[0] - 0.55, a[1] + 0.55, z + 0.02),
        ],
        NET,
        0.32,
    )
    v.tube(a, b, 0.085, NET)
    v.draw()
    s.arrow((14, 178), (14, 250), SLATE)
    s.text(6, 214, "Time", 8, SLATE, rotation=90, va="center")

    layers = [(166, 4), (182, 5), (198, 5), (214, 3)]
    nodes = [[(x, 214 + 13 * (k - (n - 1) / 2)) for k in range(n)] for x, n in layers]
    for left, right in zip(nodes, nodes[1:]):
        for p, q in product(left, right):
            s.line(p, q, color="#F0B48F", lw=0.45)
    for column in nodes:
        for p in column:
            s.disk(*p, 3.6, NET, "white", 0.7)
    s.arrow((138, 214), (157, 214))
    s.text(147, 219, "$s$", 10)
    s.arrow((223, 214), (242, 214))
    s.text(232, 219, "$r$", 10, MESSAGE_TEXT)

    v, _ = stack(246, 3, top, pair, MESSAGE)
    v.draw()
    s.arrow((367, 214), (381, 214))
    v, lift = stack(376, 1, [], unit=13.5, w=76, h=60, y=184)
    a, b = lift((1, 2.6, 0)), lift((3, 1, 0))
    v.tube(a, (b[0], a[1], 0), 0.1, INK)
    v.tube((b[0], a[1], 0), b, 0.1, INK)
    for p in (a, b):
        s.event(*v.at(*p), 4, MESSAGE)
    v.draw()
    s.text(414, 178, "$D(r)$", 9.5)
    s.arrow((447, 214), (463, 214))
    s.line((190, 178), (190, 159), (470, 159), color=MESSAGE, lw=1.1)
    s.arrow((470, 158.6), (470, 206.5), MESSAGE, 1.1)
    s.text(330, 163, "Frame bit $f$", 8.5, MESSAGE_TEXT)
    s.disk(470, 214, 6.8, lw=1)
    s.line((463.2, 214), (476.8, 214), lw=1, zorder=9)
    s.line((470, 207.2), (470, 220.8), lw=1, zorder=9)
    s.arrow((477, 214), (490, 214))
    s.text(499, 210.5, r"$\hat{o}$", 11)

    # (b) The two histories on the distance-three patch
    s.letter(0, 132, "b")

    def patch(x, y, first):
        a = 29
        at = lambda i, j: (x + a * i, y + a * j)
        square = lambda i, j: [at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)]
        for (i, j), k in (((-1, -1), CHECK), ((0, 0), CHECK), ((-1, 0), OTHER), ((0, -1), OTHER)):
            s.shape(square(i, j), k, MIST, 0.6)
        turn = np.linspace(0, np.pi, 40)
        for i, j, start, k in (
            (-0.5, 1, 0, CHECK),
            (0.5, -1, np.pi, CHECK),
            (1, 0.5, -np.pi / 2, OTHER),
            (-1, -0.5, np.pi / 2, OTHER),
        ):
            wide, deep = (0.5, 0.4) if k == CHECK else (0.4, 0.5)
            s.shape(
                [at(i + wide * np.cos(t + start), j + deep * np.sin(t + start)) for t in turn],
                k,
                MIST,
                0.6,
            )
        s.line(at(-1, -1), at(-1, 1), color="#C3CAD2", lw=6.5, zorder=3)
        for i, j in product((-1, 0, 1), repeat=2):
            s.disk(*at(i, j), 2.5, "white", SLATE, 0.8, 5)
        if first:
            s.line(at(-1, 0), at(1, 0), color=NET, lw=2, zorder=6)
            for i in (-1, 1):
                s.disk(*at(i, 0), 6.6, "white", NET, 1.5)
                s.text(*at(i, 0), "X", 8.5, NET_TEXT, va="center_baseline")
            s.disk(*at(0, 0), 7, FAULT_A, "white", 0.8)
            s.text(*at(0, 0), "Y", 8.5, "white", va="center_baseline", weight="bold")
            events = [(-0.5, -0.5), (0.5, -0.5), (0.5, 0.5)]
        else:
            s.disk(*at(-1, 1), 8.8, "white", NET, 1.5)
            s.disk(*at(-1, 1), 6.6, FAULT_B, "white", 0.6, 9)
            s.text(*at(-1, 1), "X", 8.5, "white", va="center_baseline", weight="bold")
            events = [(-0.42, 1.19)]
        for p in events:
            s.event(*at(*p), 4.2)

    for x, first, name, color in (
        (78, True, "Y fault at the center", TEXT_A),
        (266, False, "X fault at a corner", FAULT_B),
    ):
        s.text(x, 122, name + (",  $o=0$" if first else ",  $o=1$"), 9, color)
        patch(x, 68, first)
    s.arrow((126, 68), (145, 68))
    s.arrow((216, 68), (199, 68))
    s.text(172, 84, "Same message", 8.5)
    s.text(172, 68, r"$r=\varnothing$", 10.5, MESSAGE_TEXT)
    s.text(172, 54, "$f=1$", 10.5, MESSAGE_TEXT)
    s.disk(42, 7, 3.6, "white", NET, 1.3)
    s.text(50, 4.2, "Network correction", 8, ha="left")
    s.event(147, 7, 3.8)
    s.text(155, 4.2, "Detection event", 8, ha="left")
    s.line((234, 7), (246, 7), color="#C3CAD2", lw=5, solid_capstyle="butt")
    s.text(252, 4.2, "Logical observable", 8, ha="left")

    # (c) Leading powers at low noise
    s.letter(340, 132, "c")
    ax = s.panel(385, 30, 118, 90, xscale="log", yscale="log", xlim=(8e-3, 1.25), ylim=(5e-5, 2))
    x = np.array([1e-2, 1])
    ax.plot(x, x**2, color=INK, lw=1.6)
    ax.plot(x, x, color=MESSAGE, lw=1.6)
    ax.set_xticks([0.01, 0.1, 1])
    ax.set_yticks([1e-4, 1e-2, 1])
    ax.minorticks_off()
    ax.set_xlabel(r"Physical error rate $p/p_0$", labelpad=2)
    ax.set_ylabel("Relative logical error", labelpad=2)
    ax.text(0.0105, 0.16, r"Message, $\propto p$", color=MESSAGE_TEXT, size=8)
    ax.text(
        0.092, 1.6e-4, "Complete\n" + r"record, $\propto p^2$", color=INK, size=8, linespacing=1.05
    )
    s.save(output)


def tiles(v, quads, color, opacity):
    pts = np.array([p for q in quads for p in q], float)
    faces = np.array([(4, *range(4 * i, 4 * i + 4)) for i in range(len(quads))]).ravel()
    look = dict(smooth=False, specular=0, ambient=0.75, diffuse=0.3)
    v.add(v.pv.PolyData(pts, faces=faces), color, opacity, **look)


def figure2(output, values):
    """Exponents of the released networks and the loss in experimental records."""
    data, pairs, qubits, detectors, history = values
    s = Sheet(298)

    def cases(circuit, d, stage):
        v = [
            (r["lower"], r["upper"])
            for r in data
            if (r["circuit"], r["distance"], r["stage"]) == (circuit, d, stage)
        ]
        assert len(v) == 24
        return v

    # (a) Two pairs of faults with one message at distance seven
    s.letter(0, 287, "a")
    sites, gap = set(map(tuple, qubits.values())), 3.0
    place = lambda x, y, t: (y - 7, x - 6, gap * (t - 8.5))
    height = {35: 7.5, 42: 9.5, 8: 8.67, 29: 9.55}  # Between the layers that a fault connects
    for k, (left, color, ink) in enumerate(((18, FAULT_A, TEXT_A), (196, FAULT_B, FAULT_B))):
        v = Scene(s, left, 170, 130, 116, 9.4, (0, 0, 0), elevation=11.5)
        for t in range(7, 11):
            for parity, tint in ((0, "#EDF2F7"), (1, "#C6D6E5")):
                quads = [
                    [place(x + i, y + j, t) for i, j in ((0, 0), (0, 1), (1, 1), (1, 0))]
                    for x, y in sites
                    if {(x, y + 1), (x + 1, y), (x + 1, y + 1)} <= sites and (x + y) % 2 == parity
                ]
                tiles(v, quads, tint, 0.8)
            v.balls([place(*p) for p in detectors.values() if p[2] == t], 0.1, "#7F95AA")
            if k == 0:
                s.text(13, v.at(-7, 0, gap * (t - 8.5))[1] - 3, str(t), 8, SLATE)
        for q, _, events, flip in history[2 * k : 2 * k + 2]:
            here = place(*qubits[q], height[q])
            for e in events:
                v.tube(here, place(*detectors[e]), 0.16, color)
                s.event(*v.at(*place(*detectors[e])), 4.3, MESSAGE if e == 468 else INK, zorder=12)
            x, y = v.at(*here)
            s.disk(x, y, 5.2, color, "white", 0.7, 13)
            s.text(x, y, "X", 7, "white", va="center_baseline", weight="bold")
            side = -1 if q in (35, 8) else 1
            s.text(
                x + 7.5 * side, y - 2.7, str(q), 7.5, ink, "right" if side < 0 else "left", halo=2.2
            )
        v.draw()
        x, y = v.at(*place(*detectors[468]))
        s.text(x + 7, y - 1, "468", 7.5, MESSAGE_TEXT, "left", halo=2.2)
        s.text(left + 65, 287, f"History {'AB'[k]},  $o={k}$", 9, ink)
        s.text(left + 65, 163, ("4" if not k else "3") + " detection events", 8, SLATE)
    s.text(6, 228, "Detector layer", 8, SLATE, rotation=90, va="center")
    s.arrow((146, 228), (158, 228), TEXT_A)
    s.arrow((198, 228), (187, 228), FAULT_B)
    s.text(172.5, 250, "Same", 8.5)
    s.text(172.5, 240, "message", 8.5)
    s.text(172.5, 224, r"$\{468\}$", 10, MESSAGE_TEXT)
    s.text(172.5, 210, "$f=0$", 10, MESSAGE_TEXT)

    # (b) Exponent after each stage at distance five
    s.letter(338, 287, "b")
    ax = s.panel(368, 196, 136, 92, xlim=(-0.4, 3.4), ylim=(0.6, 3.35), yticks=[1, 2, 3])
    stages = [[(3, 3)] * 24] + [cases("Willow", 5, k) for k in ("Message", "Residual", "Pipeline")]
    assert all(a == b for v in stages for a, b in v)
    routes = Counter(zip(*[[a for a, _ in v] for v in stages]))
    assert routes == {(3, 2, 1, 1): 23, (3, 2, 2, 1): 1}
    ax.plot([1, 2, 3], [2, 2, 1], color=SLATE, lw=1.2, ls=(0, (3, 2)))
    ax.plot([0, 1, 2, 3], [3, 2, 1, 1], color=INK, lw=1.6)
    look = dict(ls="none", mec="white", mew=0.8, clip_on=False, zorder=5)
    ax.plot(0, 3, "D", color=INK, ms=7, **look)
    ax.plot([1, 2], [2, 1], "o", color=MESSAGE, ms=9, **look)
    ax.plot(2, 2, "o", color=MESSAGE, ms=6.5, **look)
    ax.plot(3, 1, "s", color=NET, ms=8, **look)
    for x, y, t in ((0.62, 2.62, "24 cases"), (1.42, 1.28, "23 cases"), (2.62, 1.72, "1 case")):
        ax.text(x, y, t, size=8, ha="right" if t[1] == "3" else "left")
    ax.set_xticks(
        range(4),
        ["Complete\nrecord", "Message\n$(r,f)$", "Residual\n$r$", "Released\npipeline"],
        size=7.5,
    )
    ax.set_ylabel("Error exponent", labelpad=3)

    # (c) Cases for all networks, distances and circuits
    s.letter(0, 141, "c")
    for x, m, k, size, t in (
        (40, "D", INK, 6, "Complete record"),
        (130, "o", MESSAGE, 7.5, "Message $(r,f)$"),
        (216, "s", NET, 7, "Released pipeline"),
    ):
        s.ax.plot(x, 144.5, m, color=k, ms=size, mec="white", mew=0.5)
        s.text(x + 8, 141.5, t, 8, ha="left")
    for z, circuit in enumerate(("Native", "Willow")):
        ax = s.panel(
            30 + 150 * z, 30, 138, 92, xlim=(-0.5, 2.5), ylim=(-0.55, 4.5), yticks=range(5)
        )
        ax.set_xticks(range(3), ["$d=3$", "$d=5$", "$d=7$"])
        ax.set_title(f"{circuit} circuits", size=8.5, pad=2)
        if z:
            ax.tick_params(labelleft=False)
        else:
            ax.set_ylabel("Error exponent", labelpad=3)
        for i, d in enumerate((3, 5, 7)):
            ax.plot(i, (d + 1) // 2, "D", color=INK, ms=6, mec="white", mew=0.5)
            for dx, stage, m, k in ((-0.29, "Message", "o", MESSAGE), (0.29, "Pipeline", "s", NET)):
                v = cases(circuit, d, stage)
                for hi, n in Counter(b for _, b in v).items():
                    ax.plot(i + dx, hi, m, color=k, ms=13 if m == "o" else 12, mec="white", mew=0.6)
                    ax.text(
                        i + dx, hi, str(n), color="white", size=8, ha="center", va="center_baseline"
                    )
                    if min(a for a, b in v if b == hi) < hi:
                        away = 0.2 if dx > 0 else -0.2
                        ax.annotate(
                            "",
                            (i + dx + away, hi - 0.36),
                            (i + dx + away, hi + 0.36),
                            arrowprops=dict(
                                arrowstyle="-|>,head_length=.3,head_width=.16",
                                color=k,
                                lw=0.9,
                                shrinkA=0,
                                shrinkB=0,
                            ),
                        )

    # (d) Limits from repeated messages in the experimental records
    s.letter(338, 141, "d")
    ax = s.panel(
        368,
        30,
        136,
        102,
        xlim=(0.2, 18.8),
        ylim=(3.8, 13),
        xticks=[1, 6, 12, 18],
        yticks=[4, 6, 8, 10, 12],
    )
    by = {m: [r for r in pairs if r["model"] == m] for m in ("QAdapt", "Ising-Fast")}
    order = np.argsort([r["Libra_upper_pct"] for r in by["QAdapt"]], kind="stable")
    x = np.arange(1, 19)
    top = np.array([by["QAdapt"][i]["Libra_upper_pct"] for i in order])
    assert np.allclose(top, [by["Ising-Fast"][i]["Libra_upper_pct"] for i in order])
    ax.plot(x, top, color=INK, lw=1, zorder=3)
    ax.plot(x, top, "D", color=INK, ms=3.6, mec="white", mew=0.4, zorder=5)
    handles = [Line2D([], [], color=INK, marker="D", ms=3.8, lw=1)]
    names = ["Libra, upper limit"]
    for m, dx in (("Ising-Fast", 0), ("QAdapt", -0.3)):
        y = np.array([by[m][i]["message_lower_pct"] for i in order])
        k, e, above = MODEL[m]["color"], EDGE[m], y > top
        if not dx:
            ax.vlines(x, top, y, color=MIST, lw=0.7, zorder=2)
        ax.scatter(
            x + dx,
            y,
            s=13,
            marker=MODEL[m]["marker"],
            c=np.where(above, k, "white"),
            edgecolors=e,
            linewidths=0.7,
            zorder=6,
        )
        handles.append(
            Line2D([], [], ls="none", marker=MODEL[m]["marker"], color=k, mec=e, mew=0.7, ms=4.2)
        )
        names.append(f"{m}, {above.sum()} of 18")
    ax.legend(
        handles,
        names,
        loc="upper left",
        bbox_to_anchor=(0.01, 1.02),
        fontsize=7.5,
        labelspacing=0.25,
    )
    ax.set_xlabel("Patch–basis pair", labelpad=2)
    ax.set_ylabel("Error probability (%)", labelpad=3)
    s.save(output)


def figure3(output, values):
    """The locality law and the response of the networks to gaps."""
    points, gaps = values
    s = Sheet(316)
    edges = lambda *i: {(k, k + 1) for k in i}
    histories = (
        (edges(0, 3, 4, 5, 6), edges(1, 2), 3, FAULT_A, TEXT_A, "left"),
        (edges(7, 8, 9, 10, 12), edges(11), 11, FAULT_B, FAULT_B, "right"),
    )
    s.letter(0, 305, "a")
    a, b, mid = 17.2, 11.8, 252
    for k, (faults, filled, near, color, ink, side) in enumerate(histories):
        x0 = 8 + 268 * k
        at = lambda i, j=0: (x0 + a * i, mid + b * j)
        events = boundary(faults) - {0, 13}
        assert (
            len(faults) == 5
            and boundary(faults | filled) - {0, 13} == {7}
            and faults | filled | {(i, i + 1) for i in (range(7, 13) if k == 0 else range(7))}
            == edges(*range(13))
        )
        s.text(x0 + 6.5 * a, 305, f"History {'AB'[k]}, five faults from the {side}", 9, ink)
        s.shape([at(0, -3.4), at(13, -3.4), at(13, 3.4), at(0, 3.4)], "#F5F8FA", zorder=1)
        ball = [at(near - 3), at(near, 3), at(near + 3), at(near, -3)]
        if near + 3 > 13:
            ball = [at(near - 3), at(near, 3), at(13, 1), at(13, -1), at(near, -3)]
        s.shape(ball, NET_PALE, NET, 0.7, 2, ls=(0, (3, 2)))
        for j in range(-3, 4):
            s.line(at(0, j), at(13, j), color="#B9C5D1", lw=0.45, zorder=3)
        for i in range(1, 13):
            s.line(at(i, -3.4), at(i, 3.4), color="#B9C5D1", lw=0.45, zorder=3)
            for j in range(-3, 4):
                s.disk(*at(i, j), 0.95, "white", "#8CA1B5", 0.45, 4)
        for i in (0, 13):
            s.line(at(i, -3.4), at(i, 3.4), color=SLATE, lw=3, zorder=5, solid_capstyle="butt")
        for i, j in faults:
            s.line(at(i), at(j), color="white", lw=5.4, zorder=5)
        for i, j in sorted(faults):
            s.line(at(i), at(j), color=color, lw=3.8, zorder=6, solid_capstyle="butt")
            s.disk(at(i + 0.5)[0], mid, 2.5, color, "white", 0.7, 7)
        lo, hi = min(min(e) for e in filled), max(max(e) for e in filled)
        s.line(at(lo), at(hi), color="white", lw=4.4, zorder=6)
        s.line(at(lo), at(hi), color=NET, lw=2.6, zorder=7, ls=(0, (1.6, 1)))
        for i in events:
            s.event(*at(i), 4.6, MESSAGE if i == 7 else INK)
        s.text(at(6.5 if k else 7.5)[0], mid + 3.5, "$c$", 10, MESSAGE_TEXT)
        s.text(at(near)[0], mid + 1.25 * b, r"$\ell=3$", 9, NET_TEXT, halo=3, around=NET_PALE)
        # Separations along the path
        y = mid - 4.35 * b
        for i, j, t, z in (
            (lo, hi, f"{hi - lo}-edge gap", NET_TEXT),
            (*((hi, 7) if k == 0 else (7, lo)), "4 edges", SLATE),
        ):
            p, q = at(i)[0] + 0.8, at(j)[0] - 0.8
            s.line((p, y), (q, y), color=z, lw=0.9)
            for u in (p, q):
                s.line((u, y - 2.4), (u, y + 2.4), color=z, lw=0.9)
            shift = 0 if t[0] == "4" else (-9 if k == 0 else 11)
            s.text((p + q) / 2 + shift, y - 10.5, t, 8, z)
        # The chain after the local correction
        y = 167
        s.line((x0, y), (x0 + 13 * a, y), color="#B9C5D1", lw=1)
        for i, j in faults | filled:
            s.line(
                (at(i)[0], y), (at(j)[0], y), color=color, lw=2.6, zorder=5, solid_capstyle="butt"
            )
        for i in range(1, 13):
            if i != 7:
                s.disk(at(i)[0], y, 1.3, "white", SLATE, 0.5, 6)
        for i in (0, 13):
            s.line(
                (at(i)[0], y - 4.5),
                (at(i)[0], y + 4.5),
                color=SLATE,
                lw=2,
                zorder=6,
                solid_capstyle="butt",
            )
        s.event(at(7)[0], y, 4.6, MESSAGE)
        s.text(x0 + 6.5 * a, y - 14.5, f"After correction,  $r=\\{{c\\}}$,  $b={k}$", 8.5)

    # (b) Exponents against distance
    s.letter(0, 128, "b")
    ax = s.panel(
        30,
        30,
        250,
        98,
        xlim=(2, 22.2),
        ylim=(0, 11.8),
        xticks=range(3, 22, 2),
        yticks=range(0, 12, 2),
    )

    def law(d, m, l):
        t = (d - 1) // 2
        return next(w for w in range(1, 99) if w + m * (w // (l + 1)) >= t + 1)

    d = np.arange(3, 22, 2)
    ax.plot(d, (d + 1) / 2, color=INK, lw=1.6, label="Complete record", zorder=4)
    ax.plot(
        d,
        [law(v, 1, 8) for v in d],
        color="#EFA878",
        lw=1.4,
        ls=(0, (4, 1.6)),
        label=r"Law, $m=1$, $\ell=8$",
    )
    ax.plot(d, [law(v, 2, 3) for v in d], color=NET, lw=1.6, label=r"Law, $m=2$, $\ell=3$")
    for m, dx in (("QAdapt", -0.42), ("Ising-Fast", 0), ("QuantiSpect", 0.42)):
        rows = [r for r in points if r["model"] == m]
        assert len(rows) == 10
        k = MODEL[m]
        for exact in (True, False):
            v = [
                (r["distance"] + dx, r["exponent"])
                for r in rows
                if (r["status"] == "exact") == exact
            ]
            ax.plot(
                *zip(*v),
                k["marker"],
                ms=5,
                mfc=k["color"] if exact else "white",
                mec=EDGE[m],
                mew=0.9,
                zorder=5,
            )
        ax.plot([], [], k["marker"], ms=5, color=k["color"], mec=EDGE[m], mew=0.9, label=m)
    ax.legend(
        loc="upper left", bbox_to_anchor=(0.01, 1.03), ncol=2, columnspacing=1.2, handlelength=1.8
    )
    ax.set_xlabel("Code distance", labelpad=2)
    ax.set_ylabel("Error exponent", labelpad=3)

    # (c) Response to gaps next to a boundary
    s.letter(296, 128, "c")
    for z, g in enumerate((1, 3)):
        ax = s.panel(
            332 + 90 * z,
            30,
            82,
            82,
            xlim=(0.4, 8.6),
            ylim=(-6, 106),
            xticks=[1, 4, 8],
            yticks=[0, 50, 100],
        )
        for m in ("QuantiSpect", "Ising-Fast", "QAdapt"):
            rows = sorted(
                (r["length"], r["filled"]) for r in gaps if r["model"] == m and r["gap"] == g
            )
            assert len(rows) == 8
            x, y = np.array(rows).T
            ax.plot(
                x,
                100 * y / 52,
                color=MODEL[m]["color"],
                marker=MODEL[m]["marker"],
                mec=EDGE[m],
                ms=4.4,
                mew=0.6,
                lw=1.3,
                clip_on=False,
            )
        ax.set_title(f"{g}-edge gap", size=8.5, pad=4)
        if z:
            ax.tick_params(labelleft=False)
        else:
            ax.set_ylabel("Gaps filled (%)", labelpad=2)
    s.text(418, 8, "Consecutive faults next to the gap", 9)
    s.save(output)


def figure4(output, values):
    """A fault at the end of the record, the buffer and the position control."""
    rates, positions = values
    s = Sheet(328)

    # (a) One fault between the last two layers of a distance-five graph
    s.letter(0, 317, "a")
    lift = lambda x, y, t, up=0: (x, y, 1.32 * t + up)
    p, q = (2, 0, 2), (3, 0, 3)
    for k, (left, name, ink) in enumerate(
        ((22, "Released pipeline", NET_TEXT), (276, "With a buffer", BUFFER_TEXT))
    ):
        v = Scene(s, left, 173, 172, 140, 26, (2.5, 0, 1.32 * 1.5), azimuth=-74, elevation=15)
        for t in range(4):
            held = k and t in (1, 2)
            face = "#C5CDD6" if t == 3 else (BUFFER_PALE if held else "#EEF3F7")
            wire = "#7D8B9A" if t == 3 else ("#7FB6E2" if held else "#A5B4C3")
            v.plate([lift(*c, t) for c in ((0, -2), (5, -2), (5, 2), (0, 2))], face, 0.72)
            grid = [(lift(0, y, t), lift(5, y, t)) for y in range(-2, 3)] + [
                (lift(x, -2, t), lift(x, 2, t)) for x in range(1, 5)
            ]
            v.tubes(grid, 0.011, wire)
            v.balls([lift(x, y, t) for x, y in product(range(1, 5), range(-2, 3))], 0.05, wire)
            v.tubes([(lift(x, -2, t), lift(x, 2, t)) for x in (0, 5)], 0.055, SLATE)
        posts = [(lift(x, y, 0), lift(x, y, 3)) for x, y in ((0, -2), (0, 2), (5, -2), (5, 2))]
        v.tubes(posts, 0.012, "#A5B4C3")
        v.tube(lift(*p), lift(*q), 0.1, FAULT_A)
        if k:
            s.line(
                v.at(*lift(*p)), v.at(*lift(*q)), color=INK, lw=1.5, ls=(0, (2.2, 1.6)), zorder=9
            )
        else:
            v.tube(lift(0, 0, 2, 0.1), lift(*p, 0.1), 0.1, NET)
            v.dash(lift(*q, 0.08), lift(5, 0, 3, 0.08), 0.08, INK, 0.2, 0.14)
        for e in (p, q):
            s.event(*v.at(*lift(*e)), 4.6)
        v.draw()
        s.text(left + 86, 317, name, 9, ink)
        x = left + 170
        spans = [(3, 3, "Final\nlayer", SLATE)]
        spans += (
            [(1, 2, "Buffer", BUFFER_TEXT), (0, 0, "Network\nactive", NET_TEXT)]
            if k
            else [(0, 2, "Network\nactive", NET_TEXT)]
        )
        for lo, hi, t, z in spans:
            y0, y1 = (v.at(*lift(5, 0, u))[1] for u in (lo, hi))
            y0, y1 = y0 - 9, y1 + 9
            s.line((x - 3, y0), (x, y0), (x, y1), (x - 3, y1), color=z, lw=0.9)
            s.text(x + 4, (y0 + y1) / 2, t, 8, z, "left", "center", linespacing=1.05)
    s.arrow((12, 196), (12, 290), SLATE)
    s.text(5, 243, "Time", 8, SLATE, rotation=90, va="center")
    y = 163
    for x, t in (
        (66, "Fault"),
        (128, "Network correction"),
        (246, "Matching"),
        (326, "Detection event"),
    ):
        if x == 326:
            s.event(x - 9, y + 3, 4)
        elif x == 246:
            s.line((x - 22, y + 3), (x - 5, y + 3), color=INK, lw=1.8, ls=(0, (2.2, 1.4)))
        else:
            s.line(
                (x - 22, y + 3),
                (x - 5, y + 3),
                color=FAULT_A if x == 66 else NET,
                lw=3,
                solid_capstyle="butt",
            )
        s.text(x, y, t, 8, ha="left")

    # (b) Ten-round records
    s.letter(0, 141, "b")
    kinds = (
        ("released", "Released pipeline", NET, "s"),
        ("buffer", "Buffer", BUFFER, "o"),
        ("Matching", "Complete record", INK, "D"),
    )
    get = lambda name: sorted(
        (r for r in rates if r["series"] == name), key=lambda r: r["distance"]
    )
    for z, m in enumerate(("QAdapt", "Ising-Fast")):
        ax = s.panel(
            34 + 112 * z,
            30,
            102,
            84,
            xlim=(2.4, 7.6),
            ylim=(0.2, 1.28),
            xticks=[3, 5, 7],
            yticks=[0.4, 0.8, 1.2],
        )
        for key, t, color, mark in kinds:
            rows = get(key if key == "Matching" else f"{m} {key}")
            x, y, lo, hi = (
                np.array([r[c] for r in rows]) for c in ("distance", "percent", "low95", "high95")
            )
            ax.errorbar(
                x,
                y,
                [y - lo, hi - y],
                color=color,
                marker=mark,
                ms=4.6 if mark != "D" else 4.2,
                mec="white",
                mew=0.5,
                lw=1.4,
                elinewidth=0.8,
                label=t,
            )
        ax.set_title(m, size=8.5, pad=2)
        if z:
            ax.tick_params(labelleft=False)
        else:
            ax.set_ylabel("Error per round (%)", labelpad=3)
    for x, (_, t, color, mark) in zip((30, 124, 178), kinds):
        s.line((x - 9, 144), (x + 5, 144), color=color, lw=1.4)
        s.ax.plot(x - 2, 144, mark, color=color, ms=4.6, mec="white", mew=0.5, zorder=8)
        s.text(x + 9, 141, t, 8, ha="left")
    s.text(141, 8, "Code distance", 9)

    # (c) Position and duration at distance seven
    s.letter(262, 141, "c")
    for z, place in enumerate(("start", "middle", "end")):
        ax = s.panel(
            292 + 73 * z,
            30,
            67,
            84,
            xlim=(0, 60),
            ylim=(0, 3.8),
            xticks=[10, 30, 50],
            yticks=range(4),
        )
        for m, dx in (("QAdapt", -2.6), ("Ising-Fast", 2.6)):
            rows = sorted(
                (r for r in positions if r["series"] == f"{m} {place}"), key=lambda r: r["rounds"]
            )
            x, y, lo, hi = (
                np.array([r[c] for r in rows]) for c in ("rounds", "percent", "low95", "high95")
            )
            ax.errorbar(
                x + dx,
                y,
                [y - lo, hi - y],
                ls="none",
                marker=MODEL[m]["marker"],
                ms=4.6,
                color=EDGE[m],
                mfc=MODEL[m]["color"],
                mec=EDGE[m],
                mew=0.6,
                elinewidth=0.9,
                capsize=1.8,
                capthick=0.9,
            )
        for i in range(10):
            on = {"start": i < 3, "middle": 3 <= i < 6, "end": i > 6}[place]
            s.ax.add_patch(
                Rectangle(
                    (292 + 73 * z + 6.7 * i + 0.5, 117),
                    5.7,
                    5,
                    fc=BUFFER if on else "#DCE3EA",
                    ec="none",
                    zorder=5,
                )
            )
        s.text(292 + 73 * z + 33.5, 126, place.title(), 8.5)
        if z:
            ax.tick_params(labelleft=False)
        else:
            ax.set_ylabel("Flip probability $q$ (%)", labelpad=3)
    for x, m in ((338, "QAdapt"), (418, "Ising-Fast")):
        s.ax.plot(x, 144, MODEL[m]["marker"], color=MODEL[m]["color"], mec=EDGE[m], mew=0.6, ms=4.8)
        s.text(x + 7, 141, m, 8, ha="left")
    s.text(398, 8, "Rounds", 9)
    s.save(output)


def figure5(output, rows):
    """The cluster rule at distance five and its coverage."""
    s = Sheet(276)

    # (a) Three clusters on the cubic decoding graph
    s.letter(0, 264, "a")
    one, two = {(1, 1, 0)}, {(1, 3, 1), (2, 3, 2)}
    six = {(4, j, t) for j in (0, 1) for t in (1, 2, 3)}
    path_one, path_two = [((0, 1, 0), (1, 1, 0))], [((1, 3, 1), (1, 3, 2)), ((1, 3, 2), (2, 3, 2))]
    inner = lambda e: {v for v in boundary(e) if 0 < v[0] < 5}
    far = lambda u, w: sum(abs(i - j) for i, j in zip(u, w))
    assert inner(path_one) == one and inner(path_two) == two
    assert inner([((4, 0, t), (4, 1, t)) for t in (1, 2, 3)]) == six and len(six) > 4
    assert all(far(u, w) > 2 for a, b in combinations((one, two, six), 2) for u in a for w in b)
    step = 1.62
    lift = lambda x, y, t, up=0: (x, y, step * t + up)
    v = Scene(s, 26, 18, 230, 250, 36, (2.5, 2, step * 1.5), azimuth=-72, elevation=20)
    for t in range(4):
        v.plate([lift(*c, t) for c in ((0, 0), (5, 0), (5, 4), (0, 4))], "#E8EFF6", 0.7)
        grid = [(lift(0, y, t), lift(5, y, t)) for y in range(5)] + [
            (lift(x, 0, t), lift(x, 4, t)) for x in range(1, 5)
        ]
        v.tubes(grid, 0.01, "#A5B4C3")
        v.balls([lift(x, y, t) for x, y in product(range(1, 5), range(5))], 0.045, "#8CA1B5")
        v.tubes([(lift(x, 0, t), lift(x, 4, t)) for x in (0, 5)], 0.05, SLATE)
    v.tubes(
        [(lift(x, y, 0), lift(x, y, 3)) for x, y in ((0, 0), (0, 4), (5, 0), (5, 4))],
        0.01,
        "#A5B4C3",
    )
    for a, b in path_one + path_two:
        v.tube(lift(*a, 0.08), lift(*b, 0.08), 0.08, RULE)
    v.ball(lift(1, 3, 2, 0.08), 0.08, RULE)
    box = v.pv.Box((3.62, 4.38, -0.38, 1.38, step - 0.3, 3 * step + 0.3))
    v.add(box, NET, 0.18, smooth=False, specular=0)
    v.add(box.extract_all_edges().tube(radius=0.014), NET)
    for e in one | two | six:
        s.event(*v.at(*lift(*e)), 4.8)
    v.draw()
    s.arrow((16, 62), (16, 224), SLATE)
    s.text(8, 143, "Time", 8, SLATE, rotation=90, va="center")
    for (x, y), t, z, side in (
        (v.at(*lift(1, 1, 0)), "One fault", RULE, "left"),
        (v.at(*lift(1, 3, 1.55)), "Two faults", RULE, "right"),
        (v.at(*lift(4.38, 1.38, 2)), "Three faults", NET_TEXT, "left"),
    ):
        s.text(x + (8 if side == "left" else -7), y - 3, t, 8.5, z, side, halo=2.4)
    s.event(28, 7, 4.2)
    s.text(36, 4.2, "Detection event", 8, ha="left")
    s.line((110, 7), (124, 7), color=RULE, lw=3.2, solid_capstyle="butt")
    s.text(129, 4.2, "Correction", 8, ha="left")
    s.shape([(184, 3), (194, 3), (194, 11), (184, 11)], NET_PALE, NET, 0.9)
    s.text(199, 4.2, "Forwarded cluster", 8, ha="left")

    # (b) Beyond the protected weight
    s.letter(306, 264, "b")
    a, x0, y0 = 22, 331, 156
    at = lambda i, j: (x0 + a * i, y0 + a * j)
    face = lambda pts, z: s.shape([at(*p) for p in pts], CHECK if z else OTHER, MIST, 0.6)
    for i, j in product(range(4), repeat=2):
        face([(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)], (i + j) % 2)
    turn = np.linspace(0, np.pi, 40)
    for i in range(4):
        for z, high in ((1, i % 2), (0, not i % 2)):
            sign, base = (1, 4) if high else (-1, 0)
            pts = [(i + 0.5 + 0.42 * np.cos(u), base + sign * 0.42 * np.sin(u)) for u in turn]
            face(pts if z else [(q, p) for p, q in pts], z)
    row = [at(i, 2) for i in range(5)]
    s.line(row[0], row[2], color=FAULT_A, lw=2, zorder=6)
    s.line(row[2], row[4], color=RULE, lw=2, zorder=5)
    checks = [
        {(p, q) for p in (i, i + 1) for q in (j, j + 1) if 0 <= q <= 4}
        for i in range(4)
        for j in range(-1, 5)
        if (i + j) % 2
    ]
    flipped = lambda xs: [c for c in checks if len(c & {(i, 2) for i in xs}) % 2]
    assert flipped(range(3)) == flipped((3, 4)) == [
        {(2, 1), (2, 2), (3, 1), (3, 2)}
    ] and not flipped(range(5))
    for i, j in product(range(5), repeat=2):
        if j != 2:
            s.disk(*at(i, j), 2.4, "white", SLATE, 0.8, 5)
    for i, p in enumerate(row):
        s.disk(
            *p,
            6.2,
            FAULT_A if i < 3 else "white",
            "white" if i < 3 else RULE,
            0.7 if i < 3 else 1.5,
        )
        s.text(
            *p,
            "X",
            8,
            "white" if i < 3 else RULE,
            va="center_baseline",
            weight="bold" if i < 3 else "normal",
        )
    s.event(*at(2.5, 1.5), 4.6)
    x = 440
    for y, t in ((238, "Fault"), (220, "Correction"), (202, "Flipped $Z$ check")):
        if y > 210:
            s.disk(x, y, 4.8, FAULT_A if y > 230 else "white", FAULT_A if y > 230 else RULE, 1.2)
        else:
            s.event(x, y, 4.2)
        s.text(x + 9, y - 2.8, t, 8, ha="left")
    s.text(x - 5, 181, r"Row = logical $\overline{X}$", 8, ha="left")

    # (c) Coverage of the experimental records
    s.letter(306, 124, "c")
    ax = s.panel(
        344, 30, 160, 84, xlim=(2.5, 7.5), ylim=(0, 100), xticks=[3, 5, 7], yticks=[0, 50, 100]
    )
    d = [r["distance"] for r in rows]
    ax.plot(
        d,
        [r["events"] for r in rows],
        "o-",
        color=RULE,
        ms=5,
        lw=1.5,
        mec="white",
        mew=0.5,
        clip_on=False,
        label="Events explained",
        zorder=4,
    )
    ax.plot(
        d,
        [r["records"] for r in rows],
        "s",
        ls=(0, (3, 1.6)),
        color=RULE,
        ms=4.8,
        lw=1.5,
        mec="white",
        mew=0.5,
        clip_on=False,
        label="Records resolved",
        zorder=5,
    )
    ax.legend(loc="upper right", bbox_to_anchor=(1.0, 1.0))
    ax.set_xlabel("Code distance", labelpad=2)
    ax.set_ylabel("Share (%)", labelpad=2)
    s.save(output)


def figure6(output, values):
    """Low-noise scaling, coverage, timing and the archived Willow records."""
    s = Sheet(308)
    get = lambda panel, name: np.array(sorted(values[panel][name])).T

    # (a) Low-noise curves
    s.letter(0, 297, "a")
    ax = s.panel(
        38, 188, 122, 104, xscale="log", yscale="log", xlim=(8e-6, 1.3e-3), ylim=(1e-9, 3e-2)
    )
    ax.set_yticks([1e-8, 1e-6, 1e-4, 1e-2])
    ax.set_xticks([1e-5, 1e-4, 1e-3])
    ax.minorticks_off()
    look = dict(lw=1.5, ms=4.8, mec="white", mew=0.5)
    for name, color, mark in (
        ("Released", NET, "s"),
        ("Cluster rule", RULE, "o"),
        ("Buffer", BUFFER, "o"),
    ):
        ax.plot(*get("a", name), marker=mark, color=color, **look)
    for x, y, t, c in (
        (1.05e-5, 1.3e-3, r"As released, $\propto p$", NET_TEXT),
        (1.05e-5, 7e-6, r"Buffer, $\propto p^2$", BUFFER_TEXT),
        (7e-5, 1.2e-8, r"Cluster rule, $\propto p^3$", RULE),
    ):
        ax.text(x, y, t, size=8, color=c)
    ax.set_xlabel("Physical error rate $p$", labelpad=2)
    ax.set_ylabel("Logical error probability", labelpad=2)

    # (b) Exponents
    s.letter(172, 297, "b")
    ax = s.panel(
        200, 188, 126, 104, xlim=(1.9, 8.1), ylim=(0, 4.6), xticks=[3, 5, 7], yticks=range(5)
    )
    for name, label, color, dx in (
        ("Released", "As released", NET, -0.42),
        ("Cluster rule", "Cluster rule", RULE, 0.42),
    ):
        x, y = get("b", name)
        ax.bar(x + dx, y, 0.76, color=color, label=label)
    ax.legend(loc="upper left", bbox_to_anchor=(0.01, 1.03))
    ax.set_xlabel("Code distance", labelpad=2)
    ax.set_ylabel("Error exponent", labelpad=3)

    # (c) Records resolved without a network
    s.letter(338, 297, "c")
    ax = s.panel(
        376, 188, 128, 104, xlim=(3, 42), ylim=(0, 132), xticks=[5, 10, 20, 40], yticks=[0, 50, 100]
    )
    for name, color, mark in (("Cluster rule", RULE, "o"), ("Table", TABLE, "s")):
        for p in ("0.1", "0.3"):
            dash = "-" if p == "0.1" else (0, (3, 1.6))
            ax.plot(
                *get("c", f"{name} {p}%"), marker=mark, color=color, ls=dash, clip_on=False, **look
            )
    ax.text(41, 79, "Cluster rule", size=8, color=RULE, ha="right")
    ax.text(21, 12, "Lookup table", size=8, color=SLATE)
    handles = [Line2D([], [], color=SLATE, lw=1.5, ls=k) for k in ("-", (0, (3, 1.6)))]
    ax.legend(
        handles,
        ["$p=0.1\\%$", "$p=0.3\\%$"],
        loc="upper left",
        bbox_to_anchor=(0.01, 1.03),
        ncol=2,
        columnspacing=1,
        handlelength=2,
    )
    ax.set_xlabel("Rounds", labelpad=2)
    ax.set_ylabel("Records resolved (%)", labelpad=2)

    # (d) Time of the cluster rule for a record
    s.letter(0, 139, "d")
    ax = s.panel(
        38, 30, 122, 104, yscale="log", xlim=(4.4, 13.6), ylim=(0.2, 30), xticks=[5, 7, 9, 13]
    )
    ax.set_yticks([0.3, 1, 3, 10, 30], ["0.3", "1", "3", "10", "30"])
    ax.minorticks_off()
    for name, mark, dash in (("99% of records", "s", (0, (3, 1.6))), ("Median", "o", "-")):
        ax.plot(*get("d", name), marker=mark, color=RULE, ls=dash, label=name, **look)
    ax.legend(loc="upper left", bbox_to_anchor=(0.01, 1.03))
    ax.set_xlabel("Code distance", labelpad=2)
    ax.set_ylabel("Time per record (µs)", labelpad=2)

    # (e, f) Reduction of the logical error on the archived records
    for k, (panel, m) in enumerate((("e", "QAdapt"), ("f", "Ising-Fast"))):
        left = (200, 376)[k]
        s.letter((172, 338)[k], 139, panel)
        s.text(left + 64, 139, m, 9)
        ax = s.panel(
            left,
            30,
            128,
            104,
            xlim=(1.9, 8.1),
            ylim=(0, 46),
            xticks=[3, 5, 7],
            yticks=[0, 10, 20, 30, 40],
        )
        for name, color, dx in (
            ("Buffer", BUFFER, -0.58),
            ("Cluster rule", RULE, 0),
            ("Both", BOTH, 0.58),
        ):
            x, y = get(panel, name)
            ax.bar(x + dx, y, 0.52, color=color, label=name)
            if name == "Both":
                for u, w in zip(x + dx, y):
                    ax.text(u, w + 1, f"{w:.0f}", ha="center", size=8, color=BOTH)
        ax.legend(loc="upper left", bbox_to_anchor=(0.01, 1.03))
        ax.set_xlabel("Code distance", labelpad=2)
        ax.set_ylabel("Error reduction (%)", labelpad=2)
    s.save(output)


FIGURES = (figure1, figure2, figure3, figure4, figure5, figure6)
