module

public import Predecoder.Prefactor
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section
open Filter Topology Asymptotics
namespace Predecoder.Channel
variable {H M I : Type*} (c : H → ℝ) (rate : I → ℝ)

theorem product_error (i : H) (s : Finset I) :
    (fun p => independent c (fun _ => s) rate i p - c i) =O[𝓝[>] 0] (fun p => p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [independent]; exact isBigO_zero _ _
  | @insert j s hj ih =>
    have bounded := ((tendsto_const_nhds (x := -rate j)).mul
      (independent_limit c (fun _ => s) rate i)).isBigO_one ℝ
    have step := bounded.mul (isBigO_refl (fun p : ℝ => p) (𝓝[>] 0))
    simp only [one_mul] at step
    refine (ih.add step).congr ?_ (fun _ => rfl)
    intro p
    simp only [independent,Finset.prod_insert hj]
    ring

theorem expansion [Fintype H] [DecidableEq M] (w : H → ℕ) (msg : H → M)
    (x : H → Bool) (silent : H → Finset I) (m : M) (b : Bool) (n : ℕ)
    (none : ¬early w msg x n m b) :
    (fun p => joint w msg x (independent c silent rate) p m b -
        leading w msg x c n m b * p^n) =O[𝓝[>] 0] (fun p => p^(n+1)) := by
  let A := independent c silent rate
  let term := fun i (p : ℝ) =>
    (if (msg i,x i) = (m,b) then p^w i*A i p else 0) -
      (if (msg i,x i) = (m,b) ∧ w i = n then c i else 0)*p^n
  have each (i : H) : term i =O[𝓝[>] 0] (fun p => p^(n+1)) := by
    by_cases h : (msg i,x i) = (m,b)
    · by_cases eq : w i = n
      · have prod := (product_error c rate i (silent i)).mul
          (isBigO_refl (fun p : ℝ => p^n) (𝓝[>] 0))
        refine prod.congr ?_ ?_
        · intro p
          simp only [term,h,eq,A,independent,↓reduceIte,and_self]
          ring
        · intro p
          ring
      · have hn : n+1 ≤ w i := by
          have le := le_of_not_gt (show ¬w i < n from fun lt => none ⟨i,h,lt⟩)
          omega
        have id0 : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have bound := ((id0.pow (w i-(n+1))).mul (independent_limit c silent rate i)).isBigO_one ℝ
        have prod := (isBigO_refl (fun p : ℝ => p^(n+1)) (𝓝[>] 0)).mul bound
        simp only [mul_one] at prod
        refine prod.congr ?_ (fun _ => rfl)
        intro p
        simp only [term,h,eq,A,and_false,↓reduceIte,zero_mul,sub_zero,← mul_assoc,← pow_add,Nat.add_sub_of_le hn]
    · simp only [term,h,false_and,↓reduceIte,zero_mul,sub_zero]; exact isBigO_zero _ _
  have total := IsBigO.sum (s := Finset.univ) (fun i _ => each i)
  refine total.congr ?_ (fun _ => rfl)
  intro p
  simp only [Finset.sum_apply,term,A,joint,Sampling.push,leading,Finset.sum_mul,
    Finset.sum_sub_distrib]

end Predecoder.Channel
