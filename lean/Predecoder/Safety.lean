module

public import Predecoder.Gaps

@[expose] public section

/-! Deterministic safety. A sparse input can have arbitrarily many faults
provided it splits into separated pieces with at most t faults apiece. -/
open scoped symmDiff
namespace Predecoder.Graph
variable {V : Type*} [DecidableEq V] {G : Graph V}
  {A B S T : Finset V} {b c : Bool} {w m t h : ℕ}

/-- A short history cannot have a trail between the two sides of this cut. -/
theorem Realizes.split_far (r : G.Realizes w (A ∆ B) b) (wh : w ≤ h)
    (sep : G.Far h A B) :
    ∃ u v x y, u+v = w ∧ G.Realizes u A x ∧ G.Realizes v B y ∧ b = (x ^^ y) := by
  induction w using Nat.strong_induction_on generalizing A b with
  | ind w ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨0,w,false,b,by omega,.nil,by simpa [← Finset.bot_eq_empty] using r,by simp⟩
    obtain ⟨P,g,n,_,sub,_,near,pos,le,hp,rem⟩ :=
      r.segment (Finset.mem_symmDiff.mpr (.inl ⟨hx,Finset.disjoint_left.mp sep.disj hx⟩))
    have subA : A ∆ P ⊆ A := by
      intro y hy
      rcases Finset.mem_symmDiff.mp hy with ⟨ya,_⟩|⟨yp,ya⟩
      · exact ya
      · have yb := ((Finset.mem_symmDiff.mp (sub yp)).resolve_left
          (fun z => ya z.1)).1
        exact ((sep x hx y yb).not_ge ((near y yp).trans (le.trans wh))).elim
    rw [symmDiff_right_comm] at rem
    obtain ⟨u,v,i,j,uv,ri,rj,eq⟩ := ih (w-n) (by omega) rem (by omega)
      (sep.sub subA (Finset.Subset.refl _))
    have joined := hp.add ri
    rw [symmDiff_comm A P,symmDiff_symmDiff_cancel_left] at joined
    refine ⟨n+u,v,g ^^ i,j,by omega,joined,rj,?_⟩
    cases b <;> cases g <;> cases i <;> cases j <;> first | rfl | contradiction

/-- Closure of short pieces under separated union. -/
inductive Sparse (G : Graph V) (t h : ℕ) : Finset V → Bool → Prop
  | small {w : ℕ} {A : Finset V} {b : Bool} : G.Realizes w A b → w ≤ t → Sparse G t h A b
  | join {A B : Finset V} {b c : Bool} : G.Far h A B → Sparse G t h A b → Sparse G t h B c →
      Sparse G t h (A ∪ B) (b ^^ c)

/-- Removing an entire region in the presence of any separated context. -/
def ClearsPart (G : Graph V) (t h : ℕ) (S : Finset V) (b : Bool) : Prop :=
  ∀ T, G.Far h S T → G.certify t h (S ∪ T) =
    ((G.certify t h T).1,b ^^ (G.certify t h T).2)

theorem ClearsPart.join (sep : G.Far h A B) (a : G.ClearsPart t h A b)
    (d : G.ClearsPart t h B c) : G.ClearsPart t h (A ∪ B) (b ^^ c) := by
  intro T far
  have at' := far.sub Finset.subset_union_left (Finset.Subset.refl _)
  have bt := far.sub Finset.subset_union_right (Finset.Subset.refl _)
  rw [Finset.union_assoc,a _ (sep.swap.union at'.swap).swap, d _ bt]
  exact congrArg (Prod.mk (G.certify t h T).1) (Bool.xor_assoc b c _).symm

theorem split_unlinked (ne : S.Nonempty) (bad : ¬G.Linked h S) :
    ∃ A B, A ⊂ S ∧ B ⊂ S ∧ G.Far h A B ∧ S = A ∪ B := by
  have ex : ∃ A B, G.Far h A B ∧ S ⊆ A ∪ B ∧ ¬S ⊆ A ∧ ¬S ⊆ B := by
    by_contra! no
    apply bad
    refine ⟨ne,?_⟩
    intro A B sep sub
    exact or_iff_not_imp_left.mpr (no A B sep sub)
  obtain ⟨A,B,sep,sub,na,nb⟩ := ex
  refine ⟨S ∩ A,S ∩ B,?_,?_,sep.sub Finset.inter_subset_right Finset.inter_subset_right,?_⟩
  · exact ⟨Finset.inter_subset_left,fun s => na (s.trans Finset.inter_subset_right)⟩
  · exact ⟨Finset.inter_subset_left,fun s => nb (s.trans Finset.inter_subset_right)⟩
  · ext x
    simp only [Finset.mem_union,Finset.mem_inter]
    have aux : x ∈ S → x ∈ A ∨ x ∈ B := fun m => Finset.mem_union.mp (sub m)
    tauto

theorem Cheap.clears (hd : G.Sound t) (th : t ≤ h) (p : G.Cheap t S b) :
    G.ClearsPart t h S b := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    by_cases link : G.Linked h S
    · intro T sep
      rw [← Finset.symmDiff_eq_union sep.disj]
      exact certify_clears le_rfl hd p link sep
    obtain ⟨w,wt,r⟩ := p
    rcases S.eq_empty_or_nonempty with rfl|ne
    · have zero := hd r (by omega)
      intro T _
      simp [zero]
    obtain ⟨A,B,sa,sb,sep,eq⟩ := split_unlinked ne link
    rw [eq,← Finset.symmDiff_eq_union sep.disj] at r
    obtain ⟨u,v,x,y,uv,l,f,rfl⟩ := r.split_far (wt.trans th) sep
    rw [eq]
    exact ClearsPart.join sep (ih A sa ⟨u,by omega,l⟩) (ih B sb ⟨v,by omega,f⟩)

theorem Sparse.certified (hd : G.Sound t) (th : t ≤ h) (sp : G.Sparse t h S b) :
    G.certify t h S = (∅,b) := by
  have main : G.ClearsPart t h S b := by
    induction sp with
    | small r le => exact Cheap.clears hd th ⟨_,le,r⟩
    | join sep _ _ ih jh => exact ClearsPart.join sep ih jh
  simpa [certify_empty] using main ∅ (by simp [Far])

end Predecoder.Graph
