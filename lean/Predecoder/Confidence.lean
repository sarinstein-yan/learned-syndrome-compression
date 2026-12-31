module

public import Predecoder.Collision

@[expose] public section

/-! One-sided exact binomial inversion stated via the Bernoulli-product tail. -/
namespace Predecoder.Sampling
noncomputable section

/-- Binomial upper tail, summing over masks of independent Bernoulli errors. -/
def tail (N : ℕ) (q : ℝ) (k : ℕ) :=
  ∑ u : Fin N → Bool, iid (bern q) u * (if k ≤ count u then 1 else 0)

/-- One-sided Clopper–Pearson lower endpoint, in tail-inversion form. -/
def endpoint (N : ℕ) (α : ℝ) (k : ℕ) :=
  sInf {q ∈ Set.Icc (0 : ℝ) 1 | α ≤ tail N q k}

theorem below {N k : ℕ} {α q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (bad : q < endpoint N α k) : tail N q k < α := by
  by_contra! incl
  exact bad.not_ge (csInf_le ⟨0,fun _ h => h.1.1⟩ ⟨hq,incl⟩)

variable {M : Type*} [Fintype M] [DecidableEq M] {μ : M × Bool → ℝ}

theorem tail_domination (nn : ∀ x, 0 ≤ μ x) (norm : ∑ x, μ x = 1) (N k : ℕ) :
    ∑ s : Fin N → M × Bool, iid μ s * (if k ≤ minority s then 1 else 0) ≤
      tail N (bayes μ) k := by
  let g := err (oracle μ)
  let f := fun u : Fin N → Bool => (if k ≤ count u then 1 else 0 : ℝ)
  calc
    _ ≤ ∑ s : Fin N → M × Bool, iid μ s * f (g ∘ s) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (iid_nonneg nn s)
      by_cases le : k ≤ minority s
      · simp [f,g,le,le.trans (pathwise s (oracle μ))]
      · simp only [ite_eq_right le,f]
        split <;> simp
    _ = _ := by
      rw [iid_push,show push μ g = bern (bayes μ) from oracle_law norm]
      rfl

/-- The probability that the endpoint exceeds the Bayes error is at most
alpha. This uses only oracle domination, even when many cells are singletons. -/
theorem confidence (nn : ∀ x, 0 ≤ μ x) (norm : ∑ x, μ x = 1) (N : ℕ)
    {α : ℝ} (ha : 0 ≤ α) :
    ∑ s : Fin N → M × Bool, iid μ s *
      (if bayes μ < endpoint N α (minority s) then 1 else 0) ≤ α := by
  by_cases ex : ∃ j, tail N (bayes μ) j < α
  · let j := Nat.find ex
    refine le_trans ?_ ((tail_domination nn norm N j).trans (Nat.find_spec ex).le)
    apply Finset.sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (iid_nonneg nn s)
    by_cases bad : bayes μ < endpoint N α (minority s)
    · have le : j ≤ minority s := Nat.find_min' ex (below (bayes_range nn norm) bad)
      simp [bad,le]
    · rw [ite_eq_right bad]
      split <;> simp
  · have good (s : Fin N → M × Bool) : ¬bayes μ < endpoint N α (minority s) :=
      fun bad => ex ⟨_,below (bayes_range nn norm) bad⟩
    simpa [good] using ha

end
end Predecoder.Sampling
