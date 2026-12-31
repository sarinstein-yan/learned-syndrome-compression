module

public import Predecoder.Bayes
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Filter Topology
namespace Predecoder.Channel
noncomputable section
variable {H M I : Type*} [Fintype H] [DecidableEq M]
  (w : H → ℕ) (msg : H → M) (x : H → Bool)

/-- Product of the selected alternative rates times the probabilities of
no fault at all other locations, with the common power of p removed. -/
def independent (c : H → ℝ) (silent : H → Finset I) (rate : I → ℝ) (i : H) (p : ℝ) :=
  c i * ∏ j ∈ silent i, (1-rate j*p)

omit [Fintype H] in
theorem independent_limit (c : H → ℝ) (silent : H → Finset I) (rate : I → ℝ) (i : H) :
    Tendsto (independent c silent rate i) (𝓝[>] 0) (𝓝 (c i)) := by
  have id0 : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have f := tendsto_finsetProd (silent i) (fun j _ =>
    (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := rate j)).mul id0))
  unfold independent
  simpa using (tendsto_const_nhds (x := c i)).mul f

variable (A : H → ℝ → ℝ) (c : H → ℝ)

def joint (p : ℝ) (m : M) (b : Bool) :=
  Sampling.push (fun i => p^w i * A i p) (fun i => (msg i,x i)) (m,b)

def early (n : ℕ) (m : M) (b : Bool) :=
  ∃ i, (msg i,x i) = (m,b) ∧ w i < n

def leading (n : ℕ) (m : M) (b : Bool) :=
  ∑ i, if (msg i,x i) = (m,b) ∧ w i = n then c i else 0

open Classical in
def contribution (n : ℕ) (m : M) :=
  if early w msg x n m false then leading w msg x c n m true
  else if early w msg x n m true then leading w msg x c n m false
  else min (leading w msg x c n m false) (leading w msg x c n m true)

variable {w msg x A c} {n : ℕ} {m : M} {b : Bool}

theorem cell_limit (lim : ∀ i, Tendsto (A i) (𝓝[>] 0) (𝓝 (c i)))
    (none : ¬early w msg x n m b) :
    Tendsto (fun p => joint w msg x A p m b / p^n) (𝓝[>] 0)
      (𝓝 (leading w msg x c n m b)) := by
  have id0 : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simp only [joint,Sampling.push,leading,div_eq_mul_inv,Finset.sum_mul]
  apply tendsto_finsetSum
  intro i _
  by_cases e : (msg i,x i) = (m,b)
  · have le : n ≤ w i := le_of_not_gt fun lt => none ⟨i,e,lt⟩
    have l := (id0.pow (w i-n)).mul (lim i)
    have v : (0:ℝ)^(w i-n)*c i = (if (msg i,x i) = (m,b) ∧ w i = n then c i else 0) := by
      by_cases z : w i = n
      · simp [z,e]
      · simp [e,z,zero_pow (show w i-n ≠ 0 by omega)]
    rw [← v]
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have pos : 0 < p := hp
    simp only [e,↓reduceIte]
    rw [pow_sub₀ _ (ne_of_gt pos) le]
    ring
  · simp [e]

theorem early_larger (lim : ∀ i, Tendsto (A i) (𝓝[>] 0) (𝓝 (c i)))
    (pos : ∀ i, 0 < c i) (yes : early w msg x n m b)
    (no : ¬early w msg x n m (!b)) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), joint w msg x A p m (!b) < joint w msg x A p m b := by
  obtain ⟨i,e,lt⟩ := yes
  have none : ¬early w msg x (w i) m (!b) := by
    rintro ⟨j,h,k⟩
    exact no ⟨j,h,k.trans lt⟩
  have z : leading w msg x c (w i) m (!b) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right fun h => no ⟨j,h.1,h.2.trans_lt lt⟩
  have cmp := (cell_limit lim none).eventually_lt (lim i) (by rw [z]; exact pos i)
  have nn : ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ j, 0 < A j p :=
    eventually_all.mpr fun j => (lim j).eventually (lt_mem_nhds (pos j))
  filter_upwards [cmp,nn,self_mem_nhdsWithin] with p hp ha h
  have p0 : 0 < p := h
  refine ((div_lt_iff₀ (pow_pos p0 _)).mp hp).trans_le ?_
  rw [mul_comm]
  have term := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => if (msg j,x j) = (m,b) then p^w j * A j p else 0)
    (fun j _ => by split <;> [exact mul_nonneg (by positivity) (ha j).le;exact le_rfl])
    (Finset.mem_univ i)
  rwa [ite_eq_left e] at term

theorem prefactor [Fintype M] (ho : Order w msg x n)
    (lim : ∀ i, Tendsto (A i) (𝓝[>] 0) (𝓝 (c i))) (pos : ∀ i, 0 < c i) :
    Tendsto (fun p => optimal msg x (fun i => p^w i * A i p) / p^n) (𝓝[>] 0)
      (𝓝 (∑ m, contribution w msg x c n m)) := by
  classical
  simp only [Sampling.optimal_eq,Sampling.bayes,div_eq_mul_inv,Finset.sum_mul]
  apply tendsto_finsetSum
  intro m _
  change Tendsto (fun p => min (joint w msg x A p m false) (joint w msg x A p m true)
    * (p^n)⁻¹) _ _
  simp only [← div_eq_mul_inv]
  unfold contribution
  split
  · next h =>
    have no : ¬early w msg x n m true := by
      obtain ⟨i,ei,hi⟩ := h
      rintro ⟨j,ej,hj⟩
      simp only [Prod.mk.injEq] at ei ej
      have := ho.2 (show Collision w msg x (max (w i) (w j)) from
        ⟨i,j,le_max_left _ _,le_max_right _ _,ei.1.trans ej.1.symm,by simp [ei.2,ej.2]⟩)
      omega
    refine (cell_limit lim no).congr' ?_
    filter_upwards [early_larger lim pos h no] with p hp
    simp only [Bool.not_false] at hp
    rw [min_eq_right hp.le]
  · next no =>
    split
    · next h =>
      refine (cell_limit lim no).congr' ?_
      filter_upwards [early_larger lim pos h no] with p hp
      simp only [Bool.not_true] at hp
      rw [min_eq_left hp.le]
    · next no' =>
      refine ((cell_limit lim no).min (cell_limit lim no')).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      have p0 : 0 < p := hp
      exact min_div_div_right (pow_nonneg p0.le n) _ _

end
end Predecoder.Channel
