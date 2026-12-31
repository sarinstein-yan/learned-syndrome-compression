module

public import Predecoder.Gaps

@[expose] public section

/-! A margin around a blind set. Whole visible components in the margin are
forwarded, as are the hidden events. -/
open scoped symmDiff
namespace Predecoder.Graph
variable {V : Type*} [DecidableEq V] {G : Graph V}
  {S T C R U : Finset V} {b c f : Bool} {w k h t m a z : ℕ}

open Classical in
/-- The union of all visible components whose entire support clears the margin. -/
noncomputable def clearPart (G : Graph V) (h a : ℕ) (S T : Finset V) : Finset V :=
  (T \ S).filter fun x => ∃ X ⊆ T \ S, x ∈ X ∧ G.Far a S X ∧ G.Far h X ((T \ S) \ X)

theorem clearPart_spec (G : Graph V) (h a : ℕ) (S T : Finset V) :
    let U := G.clearPart h a S T
    U ⊆ T \ S ∧ G.Far a S U ∧ G.Far h U ((T \ S) \ U) := by
  classical
  refine ⟨Finset.filter_subset _ _,?_,?_⟩
  · intro x hx y hy
    obtain ⟨_,X,_,xy,safe,_⟩ := Finset.mem_filter.mp hy
    exact safe x hx y xy
  · intro x hx y hy
    obtain ⟨_,X,sub,xx,safe,far⟩ := Finset.mem_filter.mp hx
    obtain ⟨yt,no⟩ := Finset.mem_sdiff.mp hy
    exact far x xx y (Finset.mem_sdiff.mpr ⟨yt,fun xy =>
      no (Finset.mem_filter.mpr ⟨yt,X,sub,xy,safe,far⟩)⟩)

/-- Rule(m,h,a) with hidden set S, linking radius h and guard radius a. -/
noncomputable def guarded (G : Graph V) (m h a : ℕ) (S : Finset V) : Encoder V := fun T =>
  let U := G.clearPart h a S T
  let D := G.certify m h U
  (D.1 ∪ (T \ U), D.2)

theorem guarded_parts (G : Graph V) (m h a : ℕ) (S T : Finset V) :
    let D := G.guarded m h a S T
    ∃ C k, G.Bundle m h C D.2 k ∧ G.Far a S C ∧ G.Far h (D.1 \ S) C ∧ T = D.1 ∆ C := by
  let U := G.clearPart h a S T
  let R := (G.certify m h U).1
  obtain ⟨us,safe,sep⟩ := G.clearPart_spec h a S T
  obtain ⟨C,k,pk,far,eq⟩ := (certify_only (G := G) (m := m) (h := h)) U
  have er : U = R ∪ C := eq.trans (Finset.symmDiff_eq_union far.disj)
  have cu : C ⊆ U := er.symm ▸ Finset.subset_union_right (s₁ := R)
  have ut : U ⊆ T := us.trans Finset.sdiff_subset
  have dis : Disjoint (R ∪ (T \ U)) C := by
    rw [Finset.disjoint_union_left]
    exact ⟨far.disj,Finset.disjoint_left.mpr fun _ x y => (Finset.mem_sdiff.mp x).2 (cu y)⟩
  refine ⟨C,k,pk,safe.sub (Finset.Subset.refl _) cu,?_,?_⟩
  · intro x hx y hy
    change x ∈ (R ∪ (T \ U)) \ S at hx
    obtain ⟨hx,ns⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hx with r|q
    · exact far x r y hy
    · obtain ⟨xt,xu⟩ := Finset.mem_sdiff.mp q
      exact sep.swap x (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨xt,ns⟩,xu⟩) y (cu hy)
  · change T = (R ∪ (T \ U)) ∆ C
    rw [Finset.symmDiff_eq_union dis,Finset.union_right_comm,← er,Finset.union_sdiff_of_subset ut]

theorem Bundle.shrink (pk : G.Bundle m h C f k) : G.Bundle m (min h a) C f k := by
  induction pk with
  | nil => exact .nil
  | cons cert ne far _ ih =>
    exact .cons cert ne (fun x hx y hy => lt_of_le_of_lt (min_le_left _ _) (far x hx y hy)) ih

theorem guarded_coarse (hd : G.Sound t) (mt : m ≤ t) (hs : G.Realizes w T b)
    (hw : w < threshold m (min h a) (t+1))
    (mw : G.Minimum (G.guarded m h a S T).1 c) : c = (b ^^ (G.guarded m h a S T).2) := by
  have ok : G.OnlyCheap m (min h a) (G.guarded m h a S) := by
    intro U
    obtain ⟨C,k,pk,safe,sep,eq⟩ := G.guarded_parts m h a S U
    refine ⟨C,k,pk.shrink,?_,eq⟩
    intro x hx y hy
    by_cases q : x ∈ S
    · exact lt_of_le_of_lt (min_le_right _ _) (safe x q y hy)
    · exact lt_of_le_of_lt (min_le_left _ _) (sep x (Finset.mem_sdiff.mpr ⟨hx,q⟩) y hy)
  exact matching hd mt ok hs hw mw

end Predecoder.Graph
