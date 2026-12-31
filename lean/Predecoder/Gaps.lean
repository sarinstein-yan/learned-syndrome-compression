module

public import Predecoder.Rule

@[expose] public section

/-! Sharpness by variable-length gaps on two arms of a logical path. -/
open scoped symmDiff
namespace Predecoder.Graph
variable {V : Type*} [DecidableEq V] {G : Graph V}
  {S A : Finset V} {m h t n w : ℕ}

theorem Linked.of_diam (hn : A.Nonempty) (diam : ∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ h) :
    G.Linked h A := by
  refine ⟨hn,?_⟩
  intro B C sep sub
  by_cases left : A ⊆ B
  · exact .inl left
  obtain ⟨x,xa,xb⟩ := Finset.not_subset.mp left
  have xc := (Finset.mem_union.mp (sub xa)).resolve_left xb
  right
  intro y ya
  exact (Finset.mem_union.mp (sub ya)).resolve_left fun yb =>
    (sep y yb x xc).not_ge (diam y ya x xa)

namespace Arm
variable {N : ℕ} (a : G.Arm N)

theorem along {i j : ℕ} (hi : 0 < i) (ij : i ≤ j) (jn : j ≤ N) :
    G.dist (a.vertex i) (a.vertex j) ≤ j-i := by
  induction j, ij using Nat.le_induction with
  | base => simp [G.self]
  | succ j ij ih =>
    have e := a.edge (by omega : j < N)
    have ne : a.vertex j ≠ a.vertex (j+1) := by
      intro eq
      have ge := a.geodesic j (j+1) (by omega) (by omega) jn
      rw [eq,G.self] at ge
      omega
    have adj := G.hop e (a.vertex j)
      (Finset.mem_symmDiff.mpr (.inl ⟨by simp [Leg.point,show j ≠ 0 by omega],by simp [Leg.point,ne]⟩))
      (a.vertex (j+1)) (Finset.mem_symmDiff.mpr (.inr ⟨by simp [Leg.point],
        by simp [Leg.point,show j ≠ 0 by omega,Ne.symm ne]⟩))
    have := G.tri (a.vertex i) (a.vertex j) (a.vertex (j+1))
    have := ih (by omega)
    omega

theorem linked_gap {i j : ℕ} (ij : i < j) (jn : j ≤ N) (len : j-i ≤ h) :
    G.Linked h (a.point i ∆ a.point j) := by
  apply Linked.of_diam
  · refine ⟨a.vertex j,Finset.mem_symmDiff.mpr (.inr ⟨by simp [Leg.point,show j ≠ 0 by omega],?_⟩)⟩
    intro x
    obtain ⟨pos,eq⟩ := a.pt x
    have ge := a.geodesic i j pos ij.le jn
    rw [eq,G.self] at ge
    omega
  · intro x hx y hy
    rcases Finset.mem_symmDiff.mp hx with ⟨p,_⟩|⟨p,_⟩ <;>
      rcases Finset.mem_symmDiff.mp hy with ⟨q,_⟩|⟨q,_⟩ <;>
      obtain ⟨px,rfl⟩ := a.pt p <;> obtain ⟨py,rfl⟩ := a.pt q
    · simp [G.self]
    · exact (a.along px ij.le jn).trans len
    · rw [G.symm]; exact (a.along py ij.le jn).trans len
    · simp [G.self]

theorem isolated_gap {i j : ℕ} (ij : i < j) (jn : j+(h+1) ≤ n) (late : a.Late n S) :
    G.Far h (a.point i ∆ a.point j) S := by
  intro x hx y hy
  obtain ⟨v,_,nv,vN,rfl⟩ := late y hy
  rcases Finset.mem_symmDiff.mp hx with ⟨p,_⟩|⟨p,_⟩
  · obtain ⟨pos,rfl⟩ := a.pt p
    have := a.geodesic i v pos (by omega) vN
    omega
  · obtain ⟨pos,rfl⟩ := a.pt p
    have := a.geodesic j v pos (by omega) vN
    omega

/-- Only the responses on this arm enter the construction. -/
def ClearsOn (m h : ℕ) (D : Encoder V) : Prop :=
  ∀ {A b S}, G.Cheap m A b → G.Linked h A → G.Far h A S →
    a.Late 0 A → a.Late 0 S → D (A ∆ S) = ((D S).1,b ^^ (D S).2)

/-- The budget w accommodates at most k gaps. Stop when the remaining
prefix fits without gaps. Otherwise use a gap of length min(m,n-w). -/
theorem variable_gaps {D : Encoder V} (rule : a.ClearsOn m h D) (mh : m ≤ h)
    {k : ℕ} (kw : k*(h+1) ≤ w) (fits : n ≤ w+k*m) (nn : n ≤ N) :
    ∃ P g u, u ≤ w ∧ G.Realizes u (P ∆ a.point n) (g ^^ a.label n) ∧
      ∀ S, a.Late n S → D (P ∆ S) = ((D S).1,g ^^ (D S).2) := by
  induction k generalizing n w with
  | zero =>
    simp only [zero_mul,add_zero] at fits
    refine ⟨∅,false,n,fits,?_,?_⟩
    · simpa [Leg.point,a.start,← Finset.bot_eq_empty] using a.interval (Nat.zero_le n) nn
    · intro S _
      simp [← Finset.bot_eq_empty]
  | succ k ih =>
    by_cases done : n ≤ w
    · refine ⟨∅,false,n,done,?_,?_⟩
      · simpa [Leg.point,a.start,← Finset.bot_eq_empty] using a.interval (Nat.zero_le n) nn
      · intro S _
        simp [← Finset.bot_eq_empty]
    rw [Nat.succ_mul] at kw fits
    have pm : m > 0 := by
      by_contra! bad
      rw [show m = 0 by omega,mul_zero] at fits
      omega
    let j := n-(h+1)
    let i := j-min m (n-w)
    have ij : i < j := by unfold i j; omega
    have jl : j+(h+1) = n := by unfold j; omega
    have len : j-i ≤ m := by unfold i; omega
    obtain ⟨P,g,u,uw,r,clear⟩ := ih (n := i) (w := w-(h+1))
      (by omega) (by unfold i; omega) (by omega)
    let A := a.point i ∆ a.point j
    let b := a.label i ^^ a.label j
    refine ⟨P ∆ A,g ^^ b,u+(n-j),by omega,?_,?_⟩
    · have seg := a.interval (show j ≤ n by omega) nn
      unfold A b
      rw [← symmDiff_assoc P, symmDiff_assoc (P ∆ a.point i),
          ← Bool.xor_assoc g, Bool.xor_assoc (g ^^ a.label i)]
      exact r.add seg
    · intro S late
      have early : a.Late i (A ∆ S) := by
        intro x hx
        rcases Finset.mem_symmDiff.mp hx with ⟨u,_⟩|⟨u,_⟩
        · rcases Finset.mem_symmDiff.mp u with ⟨p,_⟩|⟨p,_⟩
          · obtain ⟨pos,eq⟩ := a.pt p
            exact ⟨i,pos,le_rfl,by omega,eq⟩
          · obtain ⟨pos,eq⟩ := a.pt p
            exact ⟨j,pos,ij.le,by omega,eq⟩
        · obtain ⟨v,pos,nv,vN,eq⟩ := late x u
          exact ⟨v,pos,by omega,vN,eq⟩
      have act : D (A ∆ S) = ((D S).1,b ^^ (D S).2) :=
        rule ⟨j-i,len,a.interval ij.le (by omega)⟩
          (a.linked_gap ij (by omega) (len.trans mh)) (a.isolated_gap ij jl.le late)
          (fun x hx => by
            obtain ⟨v,p,_,q,e⟩ := early x (Finset.mem_symmDiff.mpr
              (.inl ⟨hx,Finset.disjoint_left.mp (a.isolated_gap ij jl.le late).disj hx⟩))
            exact ⟨v,p,Nat.zero_le _,q,e⟩)
          (fun x hx => by
            obtain ⟨v,p,_,q,e⟩ := late x hx
            exact ⟨v,p,Nat.zero_le _,q,e⟩)
      rw [symmDiff_assoc,clear _ early,act]
      exact congrArg (Prod.mk (D S).1) (Bool.xor_assoc g b (D S).2).symm

theorem attain {D : Encoder V} (rule : a.ClearsOn m h D) (mh : m ≤ h)
    (le : N ≤ capacity m h w) :
    ∃ S b u, u ≤ w ∧ G.Realizes u S b ∧ (D S).1 = (D (a.point N)).1 ∧
      (b ^^ (D S).2) = (a.label N ^^ (D (a.point N)).2) := by
  obtain ⟨P,g,u,uw,r,clear⟩ := a.variable_gaps rule mh
    ((Nat.le_div_iff_mul_le (by omega : 0 < h+1)).mp (le_refl (w/(h+1)))) le le_rfl
  have late : a.Late N (a.point N) := by
    intro x hx
    obtain ⟨p,eq⟩ := a.pt hx
    exact ⟨N,p,le_rfl,le_rfl,eq⟩
  refine ⟨_,_,u,uw,r,?_,?_⟩
  · rw [clear _ late]
  · rw [clear _ late]
    change ((g ^^ a.label N) ^^ (g ^^ (D (a.point N)).2)) = _
    cases g <;> cases a.label N <;> cases (D (a.point N)).2 <;> rfl
end Arm

/-- Two arms, including equal lengths for even distance. -/
theorem collision_on {D : Encoder V} (mh : m ≤ h)
    (left : G.Arm (t+1)) (right : G.Arm n) (len : n ≤ t+1)
    (lr : left.ClearsOn m h D) (rr : right.ClearsOn m h D)
    (meet : left.point (t+1) = right.point n)
    (flip : left.label (t+1) ≠ right.label n) :
    threshold m h (t+1) ∈ G.Budgets D := by
  have reach := reaches m h (t+1)
  obtain ⟨S,b,u,uw,l,x,y⟩ := left.attain lr mh reach
  obtain ⟨T,c,v,vw,r,i,j⟩ := right.attain rr mh (len.trans reach)
  refine ⟨S,T,b,c,u,v,l,r,uw,vw,by rw [x,i,meet],?_⟩
  rw [y,j,meet]
  generalize (D (right.point n)).2 = f
  cases f <;> simpa using flip

theorem collision {D : Encoder V} (rule : G.Removes m h D) (mh : m ≤ h)
    (left : G.Arm (t+1)) (right : G.Arm n) (len : n ≤ t+1)
    (meet : left.point (t+1) = right.point n)
    (flip : left.label (t+1) ≠ right.label n) :
    threshold m h (t+1) ∈ G.Budgets D :=
  collision_on mh left right len (fun c l s _ _ => rule c l s)
    (fun c l s _ _ => rule c l s) meet flip

theorem no_collision (hd : G.Sound t) (mt : m ≤ t) {D : Encoder V} (rule : G.OnlyCheap m h D)
    (hw : w ∈ G.Budgets D) : threshold m h (t+1) ≤ w := by
  obtain ⟨S,T,b,c,i,j,hs,ht,si,tj,eq,ne⟩ := hw
  by_contra! bad
  obtain ⟨u,ut,r⟩ := representative hd mt rule hs (si.trans_lt bad)
  obtain ⟨v,vt,s⟩ := representative hd mt rule ht (tj.trans_lt bad)
  rw [eq] at r
  exact ne (hd.agree r s (by omega))

theorem sharp (hd : G.Sound t) (mt : m ≤ t) (mh : m ≤ h)
    (left : G.Arm (t+1)) (right : G.Arm n) (len : n ≤ t+1)
    (meet : left.point (t+1) = right.point n)
    (flip : left.label (t+1) ≠ right.label n) :
    IsLeast (G.Budgets (G.certify m h)) (threshold m h (t+1)) :=
  ⟨collision (certify_clears mt hd) mh left right len meet flip,
   fun _ => no_collision hd mt certify_only⟩

theorem full_iff (hd : G.Sound t) (hm : 1 ≤ m) (mt : m ≤ t) (hh : 1 ≤ h)
    (left : G.Arm (t+1)) (right : G.Arm n) (len : n ≤ t+1)
    (meet : left.point (t+1) = right.point n)
    (flip : left.label (t+1) ≠ right.label n) :
    IsLeast (G.Budgets (G.certify m h)) (t+1) ↔ t ≤ h := by
  constructor
  · intro full
    have one : G.Removes 1 h (G.certify m h) := by
      rintro A b S ⟨u,le,r⟩
      exact certify_clears mt hd ⟨u,le.trans hm,r⟩
    have le := full.2 (collision one hh left right len meet flip)
    have up : threshold 1 h (t+1) ≤ t+1 := threshold_le.mpr (Nat.le_add_right _ _)
    exact (threshold_full (le_refl 1)).mp (le_antisymm up le)
  · intro th
    rw [← threshold_full hm |>.mpr th] -- rewrite only the target budget
    exact sharp hd mt (mt.trans th) left right len meet flip

end Predecoder.Graph
