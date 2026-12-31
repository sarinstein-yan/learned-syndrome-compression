module

public import Predecoder.Interface
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Exact finite i.i.d. shot laws. No binomial assumption is made on the
minority count. Only the errors of the fixed population oracle are Bernoulli. -/
namespace Predecoder.Sampling
noncomputable section

variable {X Y M : Type*} {N : ℕ}

def iid (μ : X → ℝ) (s : Fin N → X) : ℝ := ∏ i, μ (s i)

theorem iid_nonneg {μ : X → ℝ} (nn : ∀ x, 0 ≤ μ x) (s : Fin N → X) :
    0 ≤ iid μ s := Finset.prod_nonneg fun _ _ => nn _

def push [Fintype X] [DecidableEq Y] (μ : X → ℝ) (g : X → Y) (y : Y) :=
  ∑ x, if g x = y then μ x else 0

theorem iid_push [Fintype X] [Fintype Y] [DecidableEq Y] (μ : X → ℝ) (g : X → Y)
    (f : (Fin N → Y) → ℝ) :
    ∑ s, iid μ s * f (g ∘ s) = ∑ u, iid (push μ g) u * f u := by
  have fibre (u : Fin N → Y) : iid (push μ g) u =
      ∑ s : Fin N → X, if g ∘ s = u then iid μ s else 0 := by
    unfold iid push
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases eq : g ∘ s = u
    · subst u
      simp
    · rw [ite_eq_right eq]
      have bad : ∃ i, g (s i) ≠ u i := by
        by_contra! good
        exact eq (funext good)
      obtain ⟨i,ne⟩ := bad
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ne])
  simp_rw [fibre,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [ite_mul]

def count (u : Fin N → Bool) : ℕ := ∑ i, if u i then 1 else 0

def err (D : M → Bool) (x : M × Bool) : Bool := D x.1 ^^ x.2

def cell [DecidableEq M] (s : Fin N → M × Bool) (m : M) (b : Bool) : ℕ :=
  ∑ i, if (s i).1 = m then (if (s i).2 = b then 1 else 0) else 0

variable [Fintype M] [DecidableEq M]

def minority (s : Fin N → M × Bool) : ℕ :=
  ∑ m, min (cell s m false) (cell s m true)

/-- Pathwise domination for every decoder, including the population oracle. -/
theorem pathwise (s : Fin N → M × Bool) (D : M → Bool) :
    minority s ≤ count (err D ∘ s) := by
  calc
    _ ≤ ∑ m, cell s m (!(D m)) := by
      apply Finset.sum_le_sum
      intro m _
      cases D m
      · exact min_le_right _ _
      · exact min_le_left _ _
    _ = _ := by
      unfold cell count
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_ite_eq]
      simp only [Function.comp_apply,err]
      rcases Bool.eq_false_or_eq_true (s i).2 with h|h <;>
        rcases Bool.eq_false_or_eq_true (D (s i).1) with k|k <;> simp [h,k]

omit [DecidableEq M] in
def bayes (μ : M × Bool → ℝ) : ℝ := ∑ m, min (μ (m,false)) (μ (m,true))

def oracle (μ : M × Bool → ℝ) (m : M) : Bool := decide (μ (m,false) ≤ μ (m,true))

def bern (q : ℝ) (b : Bool) : ℝ := if b then q else 1-q

variable {μ : M × Bool → ℝ}

omit [DecidableEq M] in
theorem oracle_law (norm : ∑ x, μ x = 1) :
    push μ (err (oracle μ)) = bern (bayes μ) := by
  have e : push μ (err (oracle μ)) true = bayes μ := by
    unfold push bayes
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro m _
    rw [Fintype.sum_bool]
    by_cases h : μ (m,false) ≤ μ (m,true)
    · simp [err,oracle,h]
    · simp [err,oracle,h,min_eq_right (le_of_not_ge h)]
  funext b
  cases b
  · have tot : push μ (err (oracle μ)) false + push μ (err (oracle μ)) true = 1 := by
      unfold push
      rw [← Finset.sum_add_distrib,← norm]
      apply Finset.sum_congr rfl
      intro x _
      cases err (oracle μ) x <;> simp
    simp only [bern,Bool.false_eq_true,↓reduceIte]
    linarith
  · exact e

omit [DecidableEq M] in
theorem bayes_range (nn : ∀ x, 0 ≤ μ x) (norm : ∑ x, μ x = 1) :
    bayes μ ∈ Set.Icc (0 : ℝ) 1 := by
  have pos (b : Bool) : 0 ≤ push μ (err (oracle μ)) b :=
    Finset.sum_nonneg fun x _ => by split <;> [exact nn x; exact le_rfl]
  rw [oracle_law norm] at pos
  exact ⟨pos true,sub_nonneg.mp (pos false)⟩

theorem mean_count (N : ℕ) (q : ℝ) :
    ∑ s : Fin N → Bool, iid (bern q) s * count s = N * q := by
  have slot (i : Fin N) :
      ∑ s : Fin N → Bool, iid (bern q) s * (if s i then 1 else 0 : ℝ) = q := by
    let wt := fun (j : Fin N) (b : Bool) =>
      bern q b * (if i = j then (if b then 1 else 0) else 1)
    have e (j : Fin N) : ∑ b, wt j b = if i = j then q else 1 := by
      rw [Fintype.sum_bool]
      by_cases h : i = j <;> simp [wt,bern,h]
    calc
      _ = ∑ s : Fin N → Bool, ∏ j, wt j (s j) := by
        apply Finset.sum_congr rfl
        intro s _
        unfold wt iid
        rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq]
      _ = _ := by
        rw [← Fintype.prod_sum]
        simp_rw [e]
        simp
  simp only [count,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [slot]
  simp

theorem expectation (nn : ∀ x, 0 ≤ μ x) (norm : ∑ x, μ x = 1) (N : ℕ) :
    ∑ s : Fin N → M × Bool, iid μ s * minority s ≤ (N : ℝ) * bayes μ := by
  calc
    _ ≤ ∑ s : Fin N → M × Bool, iid μ s * (count (err (oracle μ) ∘ s) : ℝ) :=
      Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pathwise s _)) (iid_nonneg nn s)
    _ = _ := by
      rw [iid_push μ (err (oracle μ)) (fun u : Fin N → Bool => (count u : ℝ)),oracle_law norm]
      exact mean_count N _

end
end Predecoder.Sampling
