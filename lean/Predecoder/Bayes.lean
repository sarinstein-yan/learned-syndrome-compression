module

public import Predecoder.Confidence

@[expose] public section

/-! The Bayes quantity used in the confidence bounds equals the infimum
of the risks of the randomized backends used in the interface theorem. -/
namespace Predecoder.Sampling
open Channel
variable {M H : Type*} [Fintype M] [Fintype H] [DecidableEq M]

theorem channel_risk (msg : H → M) (x : H → Bool) (P : H → ℝ) (D : M → ℝ) :
    risk msg x P D =
      ∑ m, (push P (fun i => (msg i,x i)) (m,false) * D m +
        push P (fun i => (msg i,x i)) (m,true) * (1-D m)) := by
  unfold risk push
  simp_rw [Finset.sum_mul,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rcases Bool.eq_false_or_eq_true (x i) with e|e <;> simp [loss,ite_mul,e]

theorem optimal_eq (msg : H → M) (x : H → Bool) (P : H → ℝ) :
    optimal msg x P = bayes (push P fun i => (msg i,x i)) := by
  let Q := push P fun i => (msg i,x i)
  let D : M → ℝ := fun m => if Q (m,false) ≤ Q (m,true) then 1 else 0
  have valid : Valid D := by intro m; unfold D; split <;> simp
  have exactRisk : risk msg x P D = bayes Q := by
    rw [channel_risk]
    apply Finset.sum_congr rfl
    intro m _
    change Q (m,false) * D m + Q (m,true) * (1-D m) = min _ _
    unfold D
    split
    · next h => simp [min_eq_left h]
    · next h => simp [min_eq_right (le_of_not_ge h)]
  have lb : bayes Q ∈ lowerBounds {y | ∃ d, Valid d ∧ risk msg x P d = y} := by
    rintro _ ⟨d,ok,rfl⟩
    rw [channel_risk]
    apply Finset.sum_le_sum
    intro m _
    obtain ⟨lo,hi⟩ := ok m
    let a := Q (m,false)
    let b := Q (m,true)
    change min a b ≤ a*d m + b*(1-d m)
    have p := mul_le_mul_of_nonneg_right (min_le_left a b) lo
    have q := mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.mpr hi)
    linarith
  exact le_antisymm (csInf_le ⟨_,lb⟩ ⟨D,valid,exactRisk⟩)
    (le_csInf ⟨_,D,valid,rfl⟩ lb)

end Predecoder.Sampling
