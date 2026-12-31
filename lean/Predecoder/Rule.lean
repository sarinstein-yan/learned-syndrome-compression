module

public import Predecoder.Certified

@[expose] public section

/-! Confluence of deletions of certified connected components. -/
open scoped symmDiff
namespace Predecoder.Graph
variable {V : Type*} [DecidableEq V] {G : Graph V}
  {S A B : Finset V} {b c : Bool} {m h t : ℕ}

structure Eligible (G : Graph V) (m h : ℕ) (S A : Finset V) (b : Bool) : Prop where
  cert : G.Cheap m A b
  linked : G.Linked h A
  sub : A ⊆ S
  far : G.Far h A (S \ A)

theorem Eligible.lt (p : G.Eligible m h S A b) : (S \ A).card < S.card :=
  Finset.card_lt_card (Finset.sdiff_ssubset p.sub p.linked.active)

theorem Eligible.inside (p : G.Eligible m h S A b) (q : G.Eligible m h S B c)
    {x : V} (xa : x ∈ A) (xb : x ∈ B) : B ⊆ A := by
  rcases q.linked.side p.far (by rw [Finset.union_sdiff_of_subset p.sub]; exact q.sub) with h|h
  · exact h
  · exact ((Finset.mem_sdiff.mp (h xb)).2 xa).elim

theorem Eligible.keep (p : G.Eligible m h S A b) (dis : Disjoint A B) : G.Eligible m h (S \ B) A b := by
  refine ⟨p.cert,p.linked,Finset.subset_sdiff.mpr ⟨p.sub,dis⟩,p.far.sub
    (Finset.Subset.refl _) ?_⟩
  intro x hx
  simp only [Finset.mem_sdiff] at *
  tauto

open Classical in
/-- Pick any eligible group, remove it and recurse. The result is independent
of this choice, as witnessed by the clearing equation for every eligible group. -/
noncomputable def certify (G : Graph V) (m h : ℕ) (S : Finset V) : Finset V × Bool :=
  if p : ∃ a : Finset V × Bool, G.Eligible m h S a.1 a.2 then
    let d := certify G m h (S \ p.choose.1)
    (d.1, p.choose.2 ^^ d.2)
  else (S,false)
termination_by S.card
decreasing_by exact p.choose_spec.lt

theorem certify_only : G.OnlyCheap m h (G.certify m h) := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [certify]
    split
    · next p =>
      let a := p.choose.1
      have q : G.Eligible m h S a p.choose.2 := p.choose_spec
      obtain ⟨C,k,pk,far,eq⟩ := ih _ (Finset.sdiff_ssubset q.sub q.linked.active)
      have eq' : S \ a = (G.certify m h (S \ a)).1 ∪ C :=
        eq.trans (Finset.symmDiff_eq_union far.disj)
      have sep := q.far
      rw [eq'] at sep
      have ac := sep.sub (Finset.Subset.refl _) Finset.subset_union_right
      have ar := sep.sub (Finset.Subset.refl _) Finset.subset_union_left
      have rc := (ar.union far.swap).swap
      refine ⟨a ∪ C,k+1,.cons q.cert q.linked.active ac pk,rc,?_⟩
      change S = (G.certify m h (S \ a)).1 ∆ (a ∪ C)
      rw [Finset.symmDiff_eq_union rc.disj,Finset.union_left_comm,← eq',
          Finset.union_sdiff_of_subset q.sub]
    · exact ⟨∅,0,.nil,by simp [Far],by simp [← Finset.bot_eq_empty]⟩

theorem certify_eq (mt : m ≤ t) (hd : G.Sound t)
    (p : G.Eligible m h S A b) :
    G.certify m h S = ((G.certify m h (S \ A)).1,b ^^ (G.certify m h (S \ A)).2) := by
  classical
  induction S using Finset.strongInductionOn generalizing A b with
  | _ S ih =>
    rw [certify]
    split
    · next yes =>
      let B := yes.choose.1
      let c := yes.choose.2
      have q : G.Eligible m h S B c := yes.choose_spec
      change ((G.certify m h (S \ B)).1,c ^^ (G.certify m h (S \ B)).2) = _
      by_cases dis : Disjoint A B
      · have r1 := ih _ (Finset.sdiff_ssubset q.sub q.linked.active) (p.keep dis)
        have r2 := ih _ (Finset.sdiff_ssubset p.sub p.linked.active) (q.keep dis.symm)
        have e : (S \ B) \ A = (S \ A) \ B := by
          ext z
          simp only [Finset.mem_sdiff]
          tauto
        rw [r1,r2,e]
        simp only [← Bool.xor_assoc,Bool.xor_comm c b]
      · obtain ⟨x,xa,xb⟩ := Finset.not_disjoint_iff.mp dis
        have eq := Finset.Subset.antisymm (q.inside p xb xa) (p.inside q xa xb)
        have label := Cheap.unique hd mt p.cert (show G.Cheap m A c from eq.symm ▸ q.cert)
        rw [eq,label]
    · next no => exact (no ⟨(A,b),p⟩).elim

theorem certify_clears (mt : m ≤ t) (hd : G.Sound t) :
    G.Removes m h (G.certify m h) := by
  intro A b S e act far
  rw [Finset.symmDiff_eq_union far.disj]
  have eq : (A ∪ S) \ A = S := by
    rw [Finset.union_sdiff_distrib,Finset.sdiff_self,Finset.empty_union,
        Finset.sdiff_eq_self_of_disjoint far.disj.symm]
  have p : G.Eligible m h (A ∪ S) A b :=
    ⟨e,act,Finset.subset_union_left,by rwa [eq]⟩
  exact (certify_eq mt hd p).trans (by rw [eq])


theorem certify_empty : G.certify m h ∅ = (∅,false) := by
  classical
  rw [certify]
  split
  · next p =>
      obtain ⟨x,hx⟩ := p.choose_spec.linked.active
      exact (Finset.notMem_empty _ (p.choose_spec.sub hx)).elim
  · rfl

end Predecoder.Graph
