module

public import Predecoder.Transfer

@[expose] public section

/-! Output bits with bounded joint visibility. The XOR of the selected
edge labels can be global. No disjointness of output corrections is assumed. -/
open scoped symmDiff
namespace Predecoder.Graph
variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Graph V}
  {C : Finset V → Finset E} {M : G.Sites E} {h m n t : ℕ}

/-- Fixed read sets. Restrictions on pairs of inputs will be imposed only
on the logical path, with no bound on the rest of the graph. -/
def Reads (B : E → Finset V) (C : Finset V → Finset E) : Prop :=
  ∀ e, ∀ S T : Finset V, (∀ x ∈ B e, x ∈ S ↔ x ∈ T) → (e ∈ C S ↔ e ∈ C T)

variable {B : E → Finset V}

theorem Reads.add (vis : Reads B C) (blank : C ∅ = ∅) {S T : Finset V}
    (sep : G.Far h S T) (locality : ∀ e, ∀ x ∈ B e, x ∈ S →
      ∀ y ∈ B e, y ∈ T → G.dist x y ≤ h) : C (S ∆ T) = C S ∆ C T := by
  ext e
  have read := vis e
  rw [Finset.symmDiff_eq_union sep.disj,Finset.mem_symmDiff]
  have none {A D : Finset V} (dis : Disjoint (B e) D) :
      (e ∈ C (A ∪ D) ↔ e ∈ C A) ∧ e ∉ C D := by
    constructor
    · apply read
      intro x xb
      simp [Finset.disjoint_left.mp dis xb]
    · have eq := read D ∅ fun x xb => by simp [Finset.disjoint_left.mp dis xb]
      simpa [blank] using eq
  by_cases bs : Disjoint (B e) S
  · rw [Finset.union_comm]
    obtain ⟨a,b⟩ := none (A := T) bs
    tauto
  · obtain ⟨x,xb,xs⟩ := Finset.not_disjoint_iff.mp bs
    have bt : Disjoint (B e) T := Finset.disjoint_left.mpr fun y yb yt =>
      (sep x xs y yt).not_ge (locality e x xb xs y yb yt)
    obtain ⟨a,b⟩ := none (A := S) bt
    tauto

namespace Sites

theorem linear (M : G.Sites E) (A B : Finset E) :
    M.syndrome (A ∆ B) = M.syndrome A ∆ M.syndrome B ∧
    M.logical (A ∆ B) = (M.logical A ^^ M.logical B) := by
  have dis : Disjoint (A \ B) (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro i ia ib
    exact (Finset.mem_sdiff.mp ia).2 (Finset.mem_sdiff.mp ib).1
  have a := M.combine (Finset.disjoint_sdiff_inter A B)
  have b := M.combine (Finset.disjoint_sdiff_inter B A)
  rw [Finset.sdiff_union_inter] at a
  rw [Finset.sdiff_union_inter, Finset.inter_comm] at b
  have both := M.combine dis
  rw [Finset.symmDiff_def,both.1,both.2,a.1,a.2,b.1,b.2]
  constructor
  · rw [← symmDiff_assoc,symmDiff_right_comm,symmDiff_symmDiff_cancel_right]
  · cases M.logical (A \ B) <;> cases M.logical (B \ A) <;>
      cases M.logical (A ∩ B) <;> rfl

def network (M : G.Sites E) (C : Finset V → Finset E) : Encoder V :=
  fun S => (S ∆ M.syndrome (C S), M.logical (C S))

def CorrectAlone (M : G.Sites E) (C : Finset V → Finset E) (m h : ℕ) : Prop :=
  ∀ {A b}, G.Cheap m A b → G.Linked h A →
    M.syndrome (C A) = A ∧ M.logical (C A) = b

def ArmRange (a : G.Arm n) (B : E → Finset V) (h : ℕ) : Prop :=
  ∀ e i j, 0 < i → i ≤ j → j ≤ n → a.vertex i ∈ B e → a.vertex j ∈ B e → j-i ≤ h

theorem removes (vis : Reads B C) (blank : C ∅ = ∅) (ok : M.CorrectAlone C m h)
    {a : G.Arm n} (rad : ArmRange a B h) : a.ClearsOn m h (M.network C) := by
  intro A b S cert link sep ha hs
  have loc : ∀ e, ∀ x ∈ B e, x ∈ A → ∀ y ∈ B e, y ∈ S → G.dist x y ≤ h := by
    intro e x xb xa y yb ys
    obtain ⟨i,pi,_,li,rfl⟩ := ha x xa
    obtain ⟨j,pj,_,lj,rfl⟩ := hs y ys
    rcases le_total i j with le|le
    · exact (a.along pi le lj).trans (rad e i j pi le lj xb yb)
    · rw [G.symm]
      exact (a.along pj le li).trans (rad e j i pj le li yb xb)
  obtain ⟨u,v⟩ := ok cert link
  obtain ⟨x,y⟩ := M.linear (C A) (C S)
  simp only [network,vis.add blank sep loc,x,y,u,v]
  rw [← symmDiff_assoc,symmDiff_comm A S,symmDiff_symmDiff_cancel_right]

theorem network_bound (vis : Reads B C) (blank : C ∅ = ∅) (ok : M.CorrectAlone C m h)
    (mh : m ≤ h) (left : G.Arm (t+1)) (right : G.Arm n) (len : n ≤ t+1)
    (lr : ArmRange left B h) (rr : ArmRange right B h)
    (meet : left.point (t+1) = right.point n)
    (flip : left.label (t+1) ≠ right.label n) :
    threshold m h (t+1) ∈ G.Budgets (M.network C) :=
  collision_on mh left right len (removes vis blank ok lr) (removes vis blank ok rr) meet flip

end Sites
end Predecoder.Graph
