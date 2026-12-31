module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite binary message channels. The cost order is the smallest common
budget of two histories with the same message and different targets. -/

open Filter Topology Asymptotics
namespace Predecoder
namespace Channel

variable {H M : Type*} (w : H → ℕ) (msg : H → M) (x : H → Bool)

def Collision (n : ℕ) : Prop :=
  ∃ i j, w i ≤ n ∧ w j ≤ n ∧ msg i = msg j ∧ x i ≠ x j

def Separates (t : ℕ) : Prop :=
  ∀ i j, w i ≤ t → w j ≤ t → msg i = msg j → x i = x j

/-- At a finite order both a witness and minimality are required. -/
def Order (n : ℕ) : Prop := IsLeast {k | Collision w msg x k} n

theorem order_exists (hc : ∃ n, Collision w msg x n) :
    ∃ n, Order w msg x n := by
  classical
  exact ⟨Nat.find hc, Nat.find_spec hc, fun _ h => Nat.find_min' hc h⟩

theorem separation {n : ℕ} (ho : Order w msg x n) (t : ℕ) :
    t + 1 ≤ n ↔ Separates w msg x t := by
  constructor
  · intro h i j hi hj e
    by_contra bad
    have hl : n ≤ t := ho.2 (show Collision w msg x t from ⟨i,j,hi,hj,e,bad⟩)
    omega
  · intro h
    obtain ⟨i,j,hi,hj,e,bad⟩ := ho.1
    by_contra! hn
    exact bad (h i j (by omega) (by omega) e)

/-- A randomized decoder gives the probability of predicting true. -/
def Valid (D : M → ℝ) : Prop := ∀ m, D m ∈ Set.Icc (0 : ℝ) 1

def loss (p : ℝ) (b : Bool) := if b then 1-p else p

lemma loss_mem {D : M → ℝ} (h : Valid D) (m : M) (b : Bool) :
    loss (D m) b ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0,h1⟩ := h m
  cases b <;> simp only [loss, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
    constructor <;> linarith

variable [Fintype H]

def risk (P : H → ℝ) (D : M → ℝ) : ℝ :=
  ∑ i, P i * loss (D (msg i)) (x i)

noncomputable def optimal (P : H → ℝ) : ℝ := sInf {y | ∃ D, Valid D ∧ risk msg x P D = y}

theorem two_sided {n : ℕ} (ho : Order w msg x n)
    {P : H → ℝ} {c B p : ℝ} (hc : 0 < c) (hb : 0 < B)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hw : ∀ i, c*p^(w i) ≤ P i ∧ P i ≤ B*p^(w i)) :
    c*p^n ≤ optimal msg x P ∧ optimal msg x P ≤ (Fintype.card H * B)*p^n := by
  classical
  have p0 : 0 ≤ p := hp.1.le
  have nonneg (i : H) : 0 ≤ P i := le_trans (by positivity) (hw i).1
  have low (D : M → ℝ) (hd : Valid D) : c*p^n ≤ risk msg x P D := by
    obtain ⟨i,j,hi,hj,eq,ne⟩ := ho.1
    have ij : i ≠ j := fun h => ne (congrArg x h)
    have add : loss (D (msg i)) (x i) + loss (D (msg j)) (x j) = 1 := by
      rw [eq]
      cases ai : x i <;> cases aj : x j <;> simp_all only [loss, Bool.false_eq_true,
        ↓reduceIte, ne_eq, not_true_eq_false] <;> linarith
    have one (a : H) (ha : w a ≤ n) :
        c*p^n * loss (D (msg a)) (x a) ≤ P a * loss (D (msg a)) (x a) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p0 hp.2 ha) hc.le).trans (hw a).1)
        (loss_mem hd _ _).1
    calc
      _ = c*p^n * loss (D (msg i)) (x i) + c*p^n * loss (D (msg j)) (x j) := by
        rw [← mul_add, add, mul_one]
      _ ≤ P i * loss (D (msg i)) (x i) + P j * loss (D (msg j)) (x j) :=
        add_le_add (one i hi) (one j hj)
      _ = ∑ a ∈ ({i,j} : Finset H), P a * loss (D (msg a)) (x a) := by simp [ij]
      _ ≤ risk msg x P D := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun a _ _ => mul_nonneg (nonneg a) (loss_mem hd _ _).1
  let D : M → ℝ := fun m => if ∃ i, w i < n ∧ msg i = m ∧ x i = true then 1 else 0
  have hd : Valid D := by
    intro m
    unfold D
    split <;> simp
  have up (i : H) : P i * loss (D (msg i)) (x i) ≤ B*p^n := by
    by_cases h : w i < n
    · have zero : loss (D (msg i)) (x i) = 0 := by
        unfold D
        split
        · next yes =>
            obtain ⟨j,hj,e,xt⟩ := yes
            have hi : x i = true := by
              by_contra bad
              have hle : n ≤ max (w i) (w j) :=
                ho.2 (show Collision w msg x _ from
                  ⟨i,j,le_max_left _ _,le_max_right _ _,e.symm, fun he => bad (he.trans xt)⟩)
              omega
            simp [hi, loss]
        · next no =>
            cases hx : x i
            · simp [loss]
            · exact (no ⟨i,h,rfl,hx⟩).elim
      rw [zero,mul_zero]
      positivity
    · exact (mul_le_of_le_one_right (nonneg i) (loss_mem hd _ _).2).trans
        ((hw i).2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one p0 hp.2 (le_of_not_gt h)) hb.le))
  have lb : c*p^n ∈ lowerBounds {y | ∃ d, Valid d ∧ risk msg x P d = y} := by
    rintro _ ⟨d,ok,rfl⟩
    exact low d ok
  constructor
  · exact le_csInf ⟨_,D,hd,rfl⟩ lb
  · refine (csInf_le ⟨_,lb⟩ ⟨D,hd,rfl⟩).trans ?_
    simpa [risk, nsmul_eq_mul, mul_assoc] using
      (Finset.sum_le_card_nsmul Finset.univ _ (B*p^n) fun i _ => up i)

/-- Two uniform per-history bounds suffice. No analyticity is needed. -/
theorem theta {n : ℕ} (ho : Order w msg x n)
    (P : ℝ → H → ℝ) {c B p₀ : ℝ} (hc : 0 < c) (hb : 0 < B)
    (hp : 0 < p₀) (hw : ∀ p ∈ Set.Ioc (0 : ℝ) p₀, ∀ i,
      c*p^(w i) ≤ P p i ∧ P p i ≤ B*p^(w i)) :
    (fun p => optimal msg x (P p)) =Θ[𝓝[>] (0 : ℝ)] (fun p => p^n) := by
  have bounds : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      0 < p ∧ c*p^n ≤ optimal msg x (P p) ∧
      optimal msg x (P p) ≤ (Fintype.card H * B)*p^n := by
    apply (eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min hp zero_lt_one))).mono
    intro p h
    exact ⟨h.1, two_sided w msg x ho hc hb ⟨h.1, (le_min_iff.mp h.2).2⟩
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

end Channel
end Predecoder
