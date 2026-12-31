module

public import Predecoder.Locality

@[expose] public section

/-! Equivalent formulas for the two-parameter threshold. -/
namespace Predecoder

def capacity (m l w : ℕ) : ℕ := w + w / (l+1) * m

theorem capacity_mono {m l u w : ℕ} (le : u ≤ w) : capacity m l u ≤ capacity m l w :=
  Nat.add_le_add le (Nat.mul_le_mul_right _ (Nat.div_le_div_right le))

theorem feasible (m l n : ℕ) : ∃ w, n ≤ capacity m l w := ⟨n,Nat.le_add_right _ _⟩

/-- Least fault budget that can span n after charging the commits. -/
def threshold (m l n : ℕ) : ℕ := Nat.find (feasible m l n)

variable {m l n w t : ℕ}

theorem reaches (m l n : ℕ) : n ≤ capacity m l (threshold m l n) :=
  Nat.find_spec (feasible m l n)

theorem threshold_le : threshold m l n ≤ w ↔ n ≤ capacity m l w :=
  ⟨fun h => (reaches m l n).trans (capacity_mono h), Nat.find_min' (feasible m l n)⟩

theorem threshold_full (hm : 1 ≤ m) : threshold m l (t+1) = t+1 ↔ t ≤ l := by
  have up : threshold m l (t+1) ≤ t+1 := threshold_le.mpr (Nat.le_add_right _ _)
  constructor
  · intro eq
    by_contra! bad
    have le : 1 ≤ t / (l+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h := Nat.mul_le_mul_right m le
    have o : threshold m l (t+1) ≤ t := threshold_le.mpr (by unfold capacity; omega)
    omega
  · intro le
    have h : ¬ threshold m l (t+1) ≤ t := by
      rw [threshold_le,capacity,Nat.div_eq_of_lt (show t < l+1 by omega)]
      simp
    omega

/-- Removing a trail that reached a new group pays for a whole certificate. -/
theorem capacity_pay {a : ℕ} (ha : l+1 ≤ a) (aw : a ≤ w) :
    a + m + capacity m l (w-a) ≤ capacity m l w := by
  have step : (w-a)/(l+1) + 1 ≤ w/(l+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.succ_mul]
    have := Nat.mul_div_le (w-a) (l+1)
    rw [Nat.mul_comm] at this
    omega
  have h := Nat.mul_le_mul_right m step
  rw [Nat.succ_mul] at h
  unfold capacity
  omega

end Predecoder
