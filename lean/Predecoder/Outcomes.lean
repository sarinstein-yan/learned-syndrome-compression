module

public import Predecoder.Interface
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
open Filter Topology Asymptotics
namespace Predecoder.Outcomes
noncomputable section
variable {H M X : Type*} (w : H → ℕ) (msg : H → M) (x : H → X)

/-- At least two distinct outcomes are reachable for the same message by
budget n. Thus its second smallest finite cost (counting ties) is at most n. -/
def Second (n : ℕ) := ∃ m a b, a ≠ b ∧
  (∃ i, msg i = m ∧ x i = a ∧ w i ≤ n) ∧ (∃ j, msg j = m ∧ x j = b ∧ w j ≤ n)

variable [Fintype H] [Fintype X] [Nonempty X] [DecidableEq X]

def Valid (D : M → X → ℝ) := (∀ m a, 0 ≤ D m a) ∧ ∀ m, ∑ a, D m a = 1

def risk (P : H → ℝ) (D : M → X → ℝ) := ∑ i, P i * (1-D (msg i) (x i))

def optimal (P : H → ℝ) := sInf {r | ∃ D, Valid D ∧ risk msg x P D = r}

omit [Fintype X] [Nonempty X] in
theorem select (n : ℕ) (none : ∀ k < n, ¬Second w msg x k) (a : X) :
    ∃ f : M → X, ∀ i, w i < n → f (msg i) = x i := by
  classical
  let f := fun m => if h : ∃ i, w i < n ∧ msg i = m then x h.choose else a
  refine ⟨f,?_⟩
  intro i hi
  have h : ∃ j, w j < n ∧ msg j = msg i := ⟨i,hi,rfl⟩
  simp only [f,dite_eq_left h]
  by_contra ne
  exact none (max (w h.choose) (w i)) (max_lt h.choose_spec.1 hi)
    ⟨_,_,_,ne,⟨_,h.choose_spec.2,rfl,le_max_left _ _⟩,⟨_,rfl,rfl,le_max_right _ _⟩⟩

theorem bounds {n : ℕ} (ho : IsLeast {k | Second w msg x k} n)
    {P : H → ℝ} {p c B : ℝ} (hc : 0 < c) (hb : 0 < B) (hp : p ∈ Set.Ioc (0:ℝ) 1)
    (hw : ∀ i, c*p^(w i) ≤ P i ∧ P i ≤ B*p^(w i)) :
    c*p^n ≤ optimal msg x P ∧ optimal msg x P ≤ (Fintype.card H * B)*p^n := by
  classical
  have p0 := hp.1.le
  have nn (i : H) := le_trans (by positivity : 0 ≤ c*p^w i) (hw i).1
  obtain ⟨f,ok⟩ := select w msg x n (fun _ h e => h.not_ge (ho.2 e)) (Classical.arbitrary X)
  let D := fun m y => if f m = y then (1:ℝ) else 0
  have good : Valid D := ⟨by intros; simp [D]; split <;> simp,by simp [D]⟩
  have up (i : H) : P i * (1-D (msg i) (x i)) ≤ B*p^n := by
    by_cases h : w i < n
    · simp only [D,ok i h,↓reduceIte,sub_self,mul_zero]
      positivity
    · refine (mul_le_of_le_one_right (nn i) (by unfold D; split <;> simp)).trans ?_
      exact (hw i).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one p0 hp.2 (le_of_not_gt h)) hb.le)
  have lb : c*p^n ∈ lowerBounds {r | ∃ d, Valid d ∧ risk msg x P d = r} := by
    rintro _ ⟨d,⟨pos,norm⟩,rfl⟩
    obtain ⟨m,a,b,ab,⟨i,ei,xi,hi⟩,⟨j,ej,xj,hj⟩⟩ := ho.1
    have ij : i ≠ j := fun eq => ab (xi.symm.trans ((congrArg x eq).trans xj))
    have prob : d m a + d m b ≤ 1 := by
      rw [← norm m,← Finset.sum_pair ab]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => pos _ y
    have err (k : H) : 0 ≤ 1-d (msg k) (x k) :=
      sub_nonneg.mpr ((Finset.single_le_sum (fun y _ => pos (msg k) y)
        (Finset.mem_univ (x k))).trans_eq (norm _))
    have one (k : H) (hk : w k ≤ n) :
        c*p^n * (1-d (msg k) (x k)) ≤ P k * (1-d (msg k) (x k)) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p0 hp.2 hk) hc.le).trans (hw k).1)
        (err k)
    have sub : ∑ k ∈ ({i,j} : Finset H), P k * (1-d (msg k) (x k)) ≤ risk msg x P d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => mul_nonneg (nn k) (err k)
    rw [Finset.sum_pair ij] at sub
    refine le_trans ?_ ((add_le_add (one i hi) (one j hj)).trans sub)
    rw [ei,ej,xi,xj,← mul_add]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨le_csInf ⟨_,D,good,rfl⟩ lb,(csInf_le ⟨_,lb⟩ ⟨D,good,rfl⟩).trans ?_⟩
  simpa [risk,nsmul_eq_mul,mul_assoc] using
    (Finset.sum_le_card_nsmul Finset.univ _ (B*p^n) fun i _ => up i)

theorem theta {n : ℕ} (ho : IsLeast {k | Second w msg x k} n)
    (P : ℝ → H → ℝ) {c B p₀ : ℝ} (hc : 0 < c) (hb : 0 < B)
    (hp : 0 < p₀) (hw : ∀ p ∈ Set.Ioc (0 : ℝ) p₀, ∀ i,
      c*p^(w i) ≤ P p i ∧ P p i ≤ B*p^(w i)) :
    (fun p => optimal msg x (P p)) =Θ[𝓝[>] (0 : ℝ)] (fun p => p^n) := by
  have bounds : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      0 < p ∧ c*p^n ≤ optimal msg x (P p) ∧
      optimal msg x (P p) ≤ (Fintype.card H * B)*p^n := by
    apply (eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min hp zero_lt_one))).mono
    intro p h
    exact ⟨h.1, bounds w msg x ho hc hb ⟨h.1, (le_min_iff.mp h.2).2⟩
      (hw p ⟨h.1, (le_min_iff.mp h.2).1⟩)⟩
  constructor
  · apply IsBigO.of_bound (Fintype.card H * B)
    refine bounds.mono ?_
    rintro p ⟨h,lo,hi⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) lo),
      abs_of_nonneg (pow_nonneg h.le n)] using hi
  · apply IsBigO.of_bound c⁻¹
    refine bounds.mono ?_
    rintro p ⟨h,lo,_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) lo),
      abs_of_nonneg (pow_nonneg h.le n)]
    exact (le_inv_mul_iff₀ hc).mpr lo

end
end Predecoder.Outcomes
