module

public import Predecoder.Hidden

@[expose] public section

/-! Hidden-center witnesses. The first gap starts at the boundary and may
use the full budget even if the linking radius is smaller. -/
open scoped symmDiff
namespace Predecoder.Graph
variable {V : Type*} [DecidableEq V] {G : Graph V}
  {S T P Q : Finset V} {m h t n w a k N : ℕ} {g : Bool}

theorem guarded_on (safe : G.Far a S P) (q : Q ⊆ S)
    (cleared : G.certify m h P = (∅,g)) :
    G.guarded m h a S (P ∆ Q) = (Q,g) := by
  classical
  have pq := (safe.sub q (Finset.Subset.refl _)).disj.symm
  rw [Finset.symmDiff_eq_union pq]
  have base : (P ∪ Q) \ S = P := by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint safe.disj.symm,
      Finset.sdiff_eq_empty_iff_subset.mpr q,Finset.union_empty]
  have eq : G.clearPart h a S (P ∪ Q) = P := by
    apply Finset.Subset.antisymm ((G.clearPart_spec h a S _).1.trans base.subset)
    intro x hx
    refine Finset.mem_filter.mpr ⟨base.symm ▸ hx,P,base.symm.subset,hx,safe,?_⟩
    simp [base,Far]
  simp [guarded,eq,cleared,Finset.sdiff_eq_self_of_disjoint pq.symm]

namespace Arm
variable (p : G.Arm N)

/-- The detectors on the usable prefix avoid the entire hidden set. -/
def Clear (a : ℕ) (S : Finset V) : Prop :=
  ∀ i, 0 < i → i+(a+1) ≤ N → G.Far a S (p.point i)

theorem hidden_attain (hd : G.Sound t) (mt : m ≤ t)
    (safe : p.Clear a S) (center : p.point N ⊆ S)
    (pos : a+1 ≤ w) (fits : N ≤ w+m) :
    ∃ T b u, u ≤ w ∧ G.Realizes u T b ∧
      (G.guarded m h a S T).1 = p.point N ∧
      (b ^^ (G.guarded m h a S T).2) = p.label N := by
  let i := N-w
  have le : i ≤ N := Nat.sub_le _ _
  have cert : G.Cheap m (p.point i) (p.label i) := by
    refine ⟨i,by unfold i; omega,?_⟩
    simpa [Leg.point,p.start,← Finset.bot_eq_empty] using p.interval (Nat.zero_le i) le
  have far : G.Far a S (p.point i) := by
    by_cases z : i = 0
    · simp [z,Leg.point,Far]
    exact safe i (by omega) (by unfold i; omega)
  have clear : G.certify m h (p.point i) = (∅,p.label i) := by
    by_cases z : i = 0
    · simpa [z,Leg.point,p.start] using (certify_empty (G := G) (m := m) (h := h))
    have link : G.Linked h (p.point i) := by
      apply Linked.of_diam
      · simp [Leg.point,z]
      · intro x hx y hy
        obtain ⟨_,rfl⟩ := p.pt hx
        obtain ⟨_,rfl⟩ := p.pt hy
        simp [G.self]
    have e := certify_clears mt hd cert link (S := ∅) (by simp [Far])
    rw [certify_empty] at e
    simpa [← Finset.bot_eq_empty] using e
  have eq := guarded_on far center clear
  refine ⟨_,_,N-i,by unfold i; omega,p.interval le le_rfl,by rw [eq],?_⟩
  rw [eq]
  change ((p.label i ^^ p.label N) ^^ p.label i) = p.label N
  cases p.label i <;> cases p.label N <;> rfl

end Arm

theorem guarded_upper (hd : G.Sound t) (mt : m ≤ t)
    (left : G.Arm (t+1)) (right : G.Arm n) (len : n ≤ t+1)
    (meet : left.point (t+1) = right.point n)
    (flip : left.label (t+1) ≠ right.label n)
    (center : left.point (t+1) ⊆ S) (ls : left.Clear 0 S) (rs : right.Clear 0 S)
    (h : ℕ) : t+1-m ∈ G.Budgets (G.guarded m h 0 S) := by
  obtain ⟨A,b,u,uw,l,x,y⟩ := left.hidden_attain (w := t+1-m) (h := h) hd mt ls center
    (by omega) (by omega)
  obtain ⟨B,c,v,vw,r,i,j⟩ := right.hidden_attain (w := t+1-m) (h := h) hd mt rs
    (meet ▸ center) (by omega) (by omega)
  exact ⟨A,B,b,c,u,v,l,r,uw,vw,by rw [x,i,meet],by rwa [y,j]⟩

/-- A visible-input encoder with the hidden events carried around it. -/
def blind (S : Finset V) (D : Encoder V) : Encoder V := fun T =>
  ((D (T \ S)).1 ∆ (T ∩ S), (D (T \ S)).2)

/-- Includes the blank and every eligible visible singleton. The encoder
must also get the frame right for the whole-graph certificate. -/
def Singles (G : Graph V) (m : ℕ) (S : Finset V) (D : Encoder V) : Prop :=
  ∀ {P g}, Disjoint S P → P.card ≤ 1 → G.Cheap m P g → D P = (∅,g)

theorem Arm.blind_attain (p : G.Arm N) {D : Encoder V} (ok : G.Singles m S D)
    (safe : p.Clear 0 S) (center : p.point N ⊆ S) (pos : 0 < w) (fits : N ≤ w+m) :
    ∃ T b u, u ≤ w ∧ G.Realizes u T b ∧ (blind S D T).1 = p.point N ∧
      (b ^^ (blind S D T).2) = p.label N := by
  let i := N-w
  have le : i ≤ N := Nat.sub_le _ _
  have dis : Disjoint S (p.point i) := by
    by_cases z : i = 0
    · simp [z,Leg.point]
    · exact (safe i (by omega) (by unfold i; omega)).disj
  have card : (p.point i).card ≤ 1 := by unfold Leg.point; split <;> simp
  have cert : G.Cheap m (p.point i) (p.label i) := by
    refine ⟨i,by unfold i; omega,?_⟩
    simpa [Leg.point,p.start,← Finset.bot_eq_empty] using p.interval (Nat.zero_le i) le
  have eq : blind S D (p.point i ∆ p.point N) = (p.point N,p.label i) := by
    have pq := Finset.disjoint_of_subset_left center dis
    rw [Finset.symmDiff_eq_union pq.symm]
    have base : (p.point i ∪ p.point N) \ S = p.point i := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint dis.symm,
        Finset.sdiff_eq_empty_iff_subset.mpr center,Finset.union_empty]
    have inter : (p.point i ∪ p.point N) ∩ S = p.point N := by
      rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp dis.symm,
        Finset.inter_eq_left.mpr center,Finset.empty_union]
    unfold blind
    rw [base,inter,ok dis card cert]
    simp [← Finset.bot_eq_empty]
  refine ⟨_,_,N-i,by unfold i; omega,p.interval le le_rfl,by rw [eq],?_⟩
  rw [eq]
  change ((p.label i ^^ p.label N) ^^ p.label i) = p.label N
  cases p.label i <;> cases p.label N <;> rfl

/-- No visibility diameter or additivity assumption is needed for this
single-gap obstruction. -/
theorem blind_collision (mt : m ≤ t) {D : Encoder V} (ok : G.Singles m S D)
    (left : G.Arm (t+1)) (right : G.Arm n) (len : n ≤ t+1)
    (meet : left.point (t+1) = right.point n)
    (flip : left.label (t+1) ≠ right.label n)
    (center : left.point (t+1) ⊆ S) (ls : left.Clear 0 S) (rs : right.Clear 0 S) :
    t+1-m ∈ G.Budgets (blind S D) := by
  obtain ⟨A,b,u,uw,l,x,y⟩ := left.blind_attain (w := t+1-m) ok ls center (by omega) (by omega)
  obtain ⟨B,c,v,vw,r,i,j⟩ := right.blind_attain (w := t+1-m) ok rs (meet ▸ center)
    (by omega) (by omega)
  exact ⟨A,B,b,c,u,v,l,r,uw,vw,by rw [x,i,meet],by rwa [y,j]⟩

end Predecoder.Graph
