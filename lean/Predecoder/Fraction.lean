module

public import Predecoder.Threshold
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Filter Topology
namespace Predecoder

theorem rounding (m l n : ℕ) (hn : 0 < n) :
    n*(l+1) ≤ threshold m l n * (l+1+m) ∧
    threshold m l n * (l+1+m) ≤ n*(l+1) + (l+1)*m := by
  let w := threshold m l n
  have hit : n ≤ w + w/(l+1)*m := reaches m l n
  have pos : 0 < w := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hit
    simp at hit
    omega
  have miss : w-1 + (w-1)/(l+1)*m < n :=
    lt_of_not_ge fun e => (show w-1 < w by omega).not_ge (threshold_le.mpr e)
  have a := Nat.mul_le_mul_right (l+1) hit
  have b := Nat.mul_le_mul_right m (Nat.div_mul_le_self w (l+1))
  have c := Nat.mul_le_mul_right (l+1) (show w+(w-1)/(l+1)*m ≤ n by omega)
  have d := Nat.mul_le_mul_right m (show w ≤ (w-1)/(l+1)*(l+1)+(l+1) by
    have u := Nat.mod_add_div (w-1) (l+1)
    rw [Nat.mul_comm (l+1)] at u
    have := Nat.mod_lt (w-1) (show 0 < l+1 by omega)
    omega)
  change n*(l+1) ≤ w * _ ∧ w * _ ≤ _
  constructor <;> linarith

/-- Here n is the uncompressed exponent t+1. -/
theorem fraction (m l : ℕ) :
    Tendsto (fun n : ℕ => (threshold m l n : ℝ) / n) atTop
      (𝓝 (((l:ℝ)+1)/(l+1+m))) := by
  let r := ((l:ℝ)+1)/(l+1+m)
  have lower : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
  have upper : Tendsto (fun n : ℕ => r + (r*m)/n) atTop (𝓝 r) := by
    simpa using lower.add (tendsto_const_div_atTop_nhds_zero_nat (r*m))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_gt_atTop 0] with n hn
    unfold r
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
    exact_mod_cast (rounding m l n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have b : (threshold m l n : ℝ) * (l+1+m) ≤ (n:ℝ)*(l+1)+(l+1)*m := by
      exact_mod_cast (rounding m l n hn).2
    unfold r
    field_simp
    linarith

end Predecoder
