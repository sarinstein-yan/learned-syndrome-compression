module

public import Predecoder.Volume
public import Predecoder.Transfer

@[expose] public section
open scoped symmDiff
namespace Predecoder.Graph
variable {V E : Type*} [DecidableEq V] {G : Graph V} {h t d : ℕ}

/-- The first edge of a shortest detector-to-detector path, required only
within the indicated radius. Paths cannot use a boundary as an intermediate vertex. -/
def Paths (G : Graph V) (h : ℕ) : Prop :=
  ∀ x y, G.dist x y ≤ h → x ≠ y → ∃ z b, z ≠ x ∧ G.edge ({x} ∆ {z}) b ∧
    G.dist z y < G.dist x y

theorem Paths.route (paths : G.Paths h) {x y : V} (le : G.dist x y ≤ h) :
    ∃ b, G.Cheap (G.dist x y) ({x} ∆ {y}) b := by
  generalize eq : G.dist x y = n at *
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases e : x = y
    · subst x
      rw [symmDiff_self, Finset.bot_eq_empty]
      exact ⟨false,0,Nat.zero_le _,.nil⟩
    obtain ⟨z,b,_,edge,lt⟩ := paths x y (by omega) e
    obtain ⟨c,u,hu,p⟩ := ih (G.dist z y) (by omega) rfl (by omega)
    have r := Realizes.step edge p
    rw [symmDiff_assoc,symmDiff_symmDiff_cancel_left] at r
    exact ⟨_,_,by omega,r⟩

namespace Sites
variable [DecidableEq E] [Fintype E] (M : G.Sites E)

def incident (x : V) := Finset.univ.filter fun i => x ∈ M.supp i
def adjacent (x : V) := (M.incident x).biUnion fun i => (M.supp i).erase x

def ball : ℕ → V → Finset V
  | 0, x => {x}
  | k+1, x => insert x ((M.adjacent x).biUnion (ball k))

def linkedSites (k : ℕ) (i : E) :=
  (M.supp i).biUnion fun x => (M.ball k x).biUnion M.incident

variable {M}

omit [DecidableEq E] in
theorem ball_mem (cover : M.Complete) (paths : G.Paths h)
    {x y : V} {k : ℕ} (kh : k ≤ h) (le : G.dist x y ≤ k) : y ∈ M.ball k x := by
  induction k generalizing x with
  | zero =>
    by_cases e : x = y
    · simp [ball,e]
    obtain ⟨_,_,_,_,lt⟩ := paths x y (by omega) e
    omega
  | succ k ih =>
    rw [ball,Finset.mem_insert]
    by_cases e : x = y
    · exact Or.inl e.symm
    obtain ⟨z,b,ne,edge,lt⟩ := paths x y (le.trans kh) e
    obtain ⟨i,ei,_⟩ := cover edge
    have adj : z ∈ M.adjacent x := Finset.mem_biUnion.mpr
      ⟨i,by simp [incident,ei,Finset.mem_symmDiff,ne.symm],
        by simp [ei,Finset.mem_symmDiff,ne]⟩
    exact Or.inr (Finset.mem_biUnion.mpr ⟨z,adj,ih (x := z) (by omega) (by omega)⟩)

theorem linked_cover (cover : M.Complete) (paths : G.Paths h) :
    M.Covers h (M.linkedSites h) := by
  intro i j _ near
  unfold Far at near
  push Not at near
  obtain ⟨x,hx,y,hy,le⟩ := near
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr
    ⟨y,ball_mem cover paths le_rfl le,by simp [incident,hy]⟩⟩

omit [DecidableEq E] in
theorem ball_card (deg : ∀ x, (M.incident x).card ≤ d) (x : V) (k : ℕ) :
    (M.ball k x).card ≤ ∑ j ∈ Finset.range (k+1), d^j := by
  induction k generalizing x with
  | zero => simp [ball]
  | succ k ih =>
    have adj : (M.adjacent x).card ≤ d := by
      refine (Finset.card_biUnion_le_card_mul (M.incident x) _ 1 ?_).trans (by simpa using deg x)
      intro i hi
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hi).2]
      have := G.size (M.edge i)
      omega
    rw [ball,Finset.sum_range_succ' (fun j => d^j) (k+1)]
    simp_rw [pow_succ',← Finset.mul_sum,pow_zero]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => ih y)).trans
        (Nat.mul_le_mul_right _ adj)) 1)

theorem linked_degree (deg : ∀ x, (M.incident x).card ≤ d) (i : E) :
    (M.linkedSites h i).card ≤ 2*d*(∑ j ∈ Finset.range (h+1), d^j) := by
  rw [Nat.mul_assoc,Nat.mul_comm d]
  refine (Finset.card_biUnion_le_card_mul (M.supp i) _ _ ?_).trans
    (Nat.mul_le_mul_right _ (G.size (M.edge i)))
  intro x _
  exact (Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => deg y)).trans
    (Nat.mul_le_mul_right _ (ball_card deg x h))

/-- Independence in terms of factorization of joint occurrence probabilities. -/
theorem independent_noise {P : Finset E → ℝ} {q : ℝ} (prob : E → ℝ)
    (factor : ∀ A : Finset E, mass P (fun F => A ⊆ F) = ∏ i ∈ A, prob i)
    (bound : ∀ i, prob i ∈ Set.Icc (0:ℝ) q) : LocalNoise P q t := by
  intro A card
  rw [factor,← card]
  clear card
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    exact mul_le_mul (bound i).2 ih (Finset.prod_nonneg fun j _ => (bound j).1)
      ((bound i).1.trans (bound i).2)

theorem incidence_bound (cover : M.Complete) (paths : G.Paths h)
    (deg : ∀ x, (M.incident x).card ≤ d)
    {P : Finset E → ℝ} {a p : ℝ} (nn : ∀ F, 0 ≤ P F)
    (pos : 0 ≤ a*p) (noise : LocalNoise P (a*p) t)
    (hd : G.Sound t) (th : t ≤ h) (later : Finset V → Bool) (zero : later ∅ = false) :
    mass P (fun F => let z := G.certify t h (M.syndrome F)
                     (later z.1 ^^ z.2) ≠ M.logical F) ≤
      (Fintype.card E : ℝ) * (a^(t+1) *
        ((2*d*(∑ j ∈ Finset.range (h+1), d^j) : ℕ) : ℝ)^(2*t)) * p^(t+1) := by
  refine (volume_certified (linked_cover cover paths) (linked_degree deg)
    nn pos noise hd th later zero).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

end Sites
end Predecoder.Graph
