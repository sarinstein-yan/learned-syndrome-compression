module

public import Predecoder.Animals
public import Predecoder.Gaps

@[expose] public section

/-! Connect the graph statements to Boolean subsets of actual fault sites
and the probability exponent of the optimal randomized backend. -/
open scoped symmDiff
open Filter Topology Asymptotics
namespace Predecoder.Graph.Sites
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Graph V}
  {M : G.Sites E} {w h m t n : ℕ}

/-- The site list realizes each possible edge type at least once. -/
def Complete (M : G.Sites E) : Prop :=
  ∀ {A b}, G.edge A b → ∃ i, M.supp i = A ∧ M.bit i = b

theorem toggle (M : G.Sites E) (i : E) (F : Finset E) :
    ∃ H : Finset E, H.card ≤ F.card+1 ∧
      M.syndrome H = M.supp i ∆ M.syndrome F ∧
      M.logical H = (M.bit i ^^ M.logical F) := by
  by_cases hi : i ∈ F
  · refine ⟨F.erase i,by rw [Finset.card_erase_of_mem hi]; omega,?_⟩
    have eq : M.syndrome F = M.supp i ∆ M.syndrome (F.erase i) ∧
        M.logical F = (M.bit i ^^ M.logical (F.erase i)) := by
      have e := M.combine (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i F))
      simpa [syndrome,logical,Finset.insert_erase hi,← Finset.bot_eq_empty] using e
    rw [eq.1,eq.2,symmDiff_symmDiff_cancel_left,← Bool.xor_assoc,
        Bool.xor_self,Bool.false_xor]
    exact ⟨rfl,rfl⟩
  · refine ⟨insert i F,Finset.card_insert_le _ _,?_⟩
    unfold syndrome logical
    rw [Finset.fold_insert hi,Finset.fold_insert hi]
    exact ⟨rfl,rfl⟩

theorem from_paths (cover : M.Complete) {S : Finset V} {b : Bool}
    (r : G.Realizes w S b) :
    ∃ F : Finset E, F.card ≤ w ∧ M.syndrome F = S ∧ M.logical F = b := by
  induction r with
  | nil => exact ⟨∅,by simp [syndrome,logical]⟩
  | step e _ ih =>
    obtain ⟨F,le,rfl,rfl⟩ := ih
    obtain ⟨i,rfl,rfl⟩ := cover e
    obtain ⟨T,lt,a,b⟩ := M.toggle i F
    exact ⟨T,by omega,a,b⟩

def record (M : G.Sites E) (D : Encoder V) (F : Finset E) := (D (M.syndrome F)).1
def target (M : G.Sites E) (D : Encoder V) (F : Finset E) :=
  M.logical F ^^ (D (M.syndrome F)).2

theorem channel_iff (cover : M.Complete) (D : Encoder V) (w : ℕ) :
    Channel.Collision Finset.card (M.record D) (M.target D) w ↔ w ∈ G.Budgets D := by
  constructor
  · rintro ⟨F,H,a,b,e,ne⟩
    exact ⟨_,_,_,_,_,_,M.realizes F,M.realizes H,a,b,e,ne⟩
  · rintro ⟨S,T,b,c,i,j,hs,ht,si,tj,eq,ne⟩
    obtain ⟨F,fi,rfl,rfl⟩ := from_paths cover hs
    obtain ⟨H,hj,rfl,rfl⟩ := from_paths cover ht
    exact ⟨F,H,fi.trans si,hj.trans tj,eq,ne⟩

theorem channel_order (cover : M.Complete) (D : Encoder V) (w : ℕ) :
    Channel.Order Finset.card (M.record D) (M.target D) w ↔ IsLeast (G.Budgets D) w := by
  have eq : {j | Channel.Collision Finset.card (M.record D) (M.target D) j} = G.Budgets D :=
    Set.ext fun j => channel_iff cover D j
  unfold Channel.Order
  rw [eq]

variable [Fintype E]

/-- Complete finite location model, from the geometry to a two-sided
small-noise risk law for the randomized residual-only optimum. -/
theorem risk_law (cover : M.Complete)
    (hd : G.Sound t) (mt : m ≤ t) (mh : m ≤ h)
    (left : G.Arm (t+1)) (right : G.Arm n) (len : n ≤ t+1)
    (meet : left.point (t+1) = right.point n)
    (flip : left.label (t+1) ≠ right.label n)
    (P : ℝ → Finset E → ℝ) {c B p₀ : ℝ} (hc : 0 < c) (hb : 0 < B)
    (hp : 0 < p₀) (hw : ∀ p ∈ Set.Ioc (0 : ℝ) p₀, ∀ F,
      c*p^F.card ≤ P p F ∧ P p F ≤ B*p^F.card) :
    (fun p => Channel.optimal (M.record (G.certify m h)) (M.target (G.certify m h))
      (P p)) =Θ[𝓝[>] (0 : ℝ)] (fun p => p^(threshold m h (t+1))) :=
  Channel.theta Finset.card _ _ ((channel_order cover _ _).mpr
    (sharp hd mt mh left right len meet flip)) P hc hb hp hw

end Predecoder.Graph.Sites
