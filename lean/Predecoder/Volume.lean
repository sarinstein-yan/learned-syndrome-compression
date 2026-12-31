module

public import Predecoder.Animals

@[expose] public section

/-! Local-stochastic bound with the auxiliary degree as parameter. -/
namespace Predecoder.Graph.Sites
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  {G : Graph V} {M : G.Sites E} {N : E → Finset E}
  {t h D : ℕ} {q : ℝ} {P : Finset E → ℝ}

open Classical in
noncomputable def mass (P : Finset E → ℝ) (event : Finset E → Prop) : ℝ :=
  ∑ F, if event F then P F else 0

/-- Only intersections on t+1 distinct sites are required. q can be a*p. -/
def LocalNoise (P : Finset E → ℝ) (q : ℝ) (t : ℕ) : Prop :=
  ∀ A : Finset E, A.card = t+1 → mass P (fun F => A ⊆ F) ≤ q^(t+1)

theorem volume (cov : M.Covers h N) (deg : ∀ i, (N i).card ≤ D)
    (nn : ∀ F, 0 ≤ P F) (pos : 0 ≤ q) (noise : LocalNoise P q t)
    (fail base : Finset E → Prop)
    (good : ∀ F, G.Sparse t h (M.syndrome F) (M.logical F) → fail F → base F) :
    mass P fail ≤ mass P base + (Fintype.card E : ℝ) * D^(2*t) * q^(t+1) := by
  classical
  let C := Animal.candidates N t
  let contribution := fun (A F : Finset E) => @ite ℝ (A ⊆ F) (Classical.propDecidable _) (P F) 0
  have c0 (A F : Finset E) : 0 ≤ contribution A F := by
    unfold contribution
    split <;> [exact nn F; exact le_rfl]
  have union : mass P fail ≤ mass P base + ∑ A ∈ C, mass P (fun F => A ⊆ F) := by
    unfold mass
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro F _
    change (if fail F then P F else 0) ≤
      (if base F then P F else 0) + ∑ A ∈ C, contribution A F
    have sum0 := Finset.sum_nonneg (s := C) (fun A _ => c0 A F)
    by_cases f : fail F
    · rw [ite_eq_left f]
      rcases sparse_or_animal cov F t with sp|⟨A,ca,sub⟩
      · rw [ite_eq_left (good F sp f)]
        exact le_add_of_nonneg_right sum0
      · have a : contribution A F ≤ ∑ B ∈ C, contribution B F :=
          Finset.single_le_sum (fun B _ => c0 B F) ca
        rw [show contribution A F = P F from by simp [contribution,sub]] at a
        exact a.trans (le_add_of_nonneg_left (by split <;> [exact nn F; exact le_rfl]))
    · rw [ite_eq_right f]
      exact add_nonneg (by split <;> [exact nn F; exact le_rfl]) sum0
  refine union.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _A ∈ C, q^(t+1) := Finset.sum_le_sum fun A ha =>
      noise A (Finset.mem_filter.mp ha).2
    _ = (C.card : ℝ)*q^(t+1) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have bound : C.card ≤ Fintype.card E * D^(2*t) := Animal.count_candidates deg t
      exact_mod_cast bound

theorem volume_certified (cov : M.Covers h N) (deg : ∀ i, (N i).card ≤ D)
    (nn : ∀ F, 0 ≤ P F) (pos : 0 ≤ q) (noise : LocalNoise P q t)
    (hd : G.Sound t) (th : t ≤ h)
    (later : Finset V → Bool) (zero : later ∅ = false) :
    mass P (fun F => let z := G.certify t h (M.syndrome F)
                     (later z.1 ^^ z.2) ≠ M.logical F) ≤
      (Fintype.card E : ℝ) * D^(2*t) * q^(t+1) := by
  have empty : mass P (fun _ => False) = 0 := by simp [mass]
  refine (volume cov deg nn pos noise _ (fun _ => False) ?_).trans (by rw [empty,zero_add])
  intro F sp
  simp [sp.certified hd th,zero]

end Predecoder.Graph.Sites
