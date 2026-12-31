module

public import Predecoder.Visibility

@[expose] public section

/-! A visibility obstruction from sliding odd blocks on an open path. -/
open scoped symmDiff
namespace Predecoder.Graph
variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Graph V}
  {B : E → Finset V} {C : Finset V → Finset E} {M : G.Sites E} {h m n k i : ℕ}

/-- Index n+1 internal detectors by 0,...,n. The linear map ref labels a
syndrome by independently sending each detector to the left boundary. -/
structure Straight (G : Graph V) (n : ℕ) where
  v : ℕ → V
  ref : Finset V → Bool
  add : ∀ A B, ref (A ∆ B) = (ref A ^^ ref B)
  simple : ∀ i j, i < j → j ≤ n → v i ≠ v j
  left : G.edge {v 0} (ref {v 0})
  right : G.edge {v n} (!(ref {v n}))
  step : ∀ i < n, G.edge ({v i} ∆ {v (i+1)}) (ref ({v i} ∆ {v (i+1)}))

theorem Reads.mixed (vis : Reads B C) {x y : V} (sep : ∀ e, x ∈ B e → y ∉ B e)
    (S : Finset V) :
    C ({x} ∆ ({y} ∆ S)) ∆ C S = C ({x} ∆ S) ∆ C ({y} ∆ S) := by
  ext e
  have read := vis e
  have skip {z} (nz : z ∉ B e) (U : Finset V) : e ∈ C ({z} ∆ U) ↔ e ∈ C U := by
    apply read
    intro a ha
    have ne : a ≠ z := fun eq => nz (eq ▸ ha)
    simp [Finset.mem_symmDiff,ne]
  rw [Finset.mem_symmDiff,Finset.mem_symmDiff]
  by_cases hx : x ∈ B e
  · have hy : y ∉ B e := sep e hx
    rw [symmDiff_left_comm ({x} : Finset V) {y},skip hy,skip hy]
  · rw [skip hx,skip hx]
    tauto

namespace Straight
variable (a : G.Straight n)

def band (i k : ℕ) : Finset V := (Finset.Ico i (i+k)).image a.v

theorem different {i j : ℕ} (ij : i < j) (jn : j ≤ n) : a.v i ≠ a.v j := by
  exact a.simple i j ij jn

def RangeOn (B : E → Finset V) (h : ℕ) : Prop :=
  ∀ e i j, i ≤ j → j ≤ n → a.v i ∈ B e → a.v j ∈ B e → j-i ≤ h

theorem head (lim : i+k ≤ n) :
    a.band i (k+1) = {a.v i} ∆ a.band (i+1) k := by
  have ne : a.v i ∉ a.band (i+1) k := by
    intro h
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
    obtain ⟨_,_⟩ := Finset.mem_Ico.mp hj
    exact a.different (by omega) (by omega) e.symm
  rw [Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr ne),
      Finset.singleton_union,band,band,← Finset.image_insert,
      show i+1+k = i+(k+1) by omega,Finset.insert_Ico_add_one_left_eq_Ico (by omega)]

theorem last (lim : i+k ≤ n) :
    a.band i (k+1) = {a.v (i+k)} ∆ a.band i k := by
  have ne : a.v (i+k) ∉ a.band i k := by
    intro h
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
    exact a.different (Finset.mem_Ico.mp hj).2 lim e
  rw [Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr ne),
      Finset.singleton_union,band,band,← Finset.image_insert,
      Finset.insert_Ico_right_eq_Ico_add_one (by omega),Nat.add_assoc]

theorem linked (hh : 1 ≤ h) (lim : i+k ≤ n) : G.Linked h (a.band i (k+1)) := by
  have mem (x : ℕ) (hx : i ≤ x) (le : x ≤ i+k) : a.v x ∈ a.band i (k+1) :=
    Finset.mem_image.mpr ⟨x,Finset.mem_Ico.mpr ⟨hx,by omega⟩,rfl⟩
  have all {B D : Finset V} (sep : G.Far h B D) (sub : a.band i (k+1) ⊆ B ∪ D)
      (first : a.v i ∈ B) : a.band i (k+1) ⊆ B := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ij,end'⟩ := Finset.mem_Ico.mp hj
    clear hj hz
    induction j,ij using Nat.le_induction with
    | base => exact first
    | succ j ij ih =>
      have prev := ih (by omega)
      have ne := a.different (show j < j+1 by omega) (by omega)
      have hop := G.hop (a.step j (by omega)) (a.v j)
        (by simp [Finset.mem_symmDiff,ne]) (a.v (j+1))
        (by simp [Finset.mem_symmDiff,ne.symm])
      exact (Finset.mem_union.mp (sub (mem _ (by omega) (by omega)))).resolve_right
        (fun d => (sep _ prev _ d).not_ge (hop.trans hh))
  have first := mem i le_rfl (by omega)
  refine ⟨⟨_,first⟩,?_⟩
  intro B D sep sub
  rcases Finset.mem_union.mp (sub first) with b|d
  · exact .inl (all sep sub b)
  · exact .inr (all sep.swap (by rwa [Finset.union_comm]) d)

theorem even (lim : i+2*k ≤ n+1) :
    G.Realizes k (a.band i (2*k)) (a.ref (a.band i (2*k))) := by
  induction k generalizing i with
  | zero =>
    have z := a.add ∅ ∅
    simp [← Finset.bot_eq_empty] at z
    rw [show a.band i (2*0) = ∅ by simp [band]]
    simpa [← Finset.bot_eq_empty,z] using (Realizes.nil (G := G))
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,a.head (by omega),a.head (by omega),
        ← symmDiff_assoc,a.add]
    exact .step (a.step i (by omega)) (ih (by omega))

def delta (M : G.Sites E) (C : Finset V → Finset E) (S : Finset V) :=
  M.logical (C S) ^^ a.ref S

theorem mixed (vis : Reads B C) {x y : V} (sep : ∀ e, x ∈ B e → y ∉ B e)
    (S : Finset V) :
    (a.delta M C ({x} ∆ ({y} ∆ S)) ^^ a.delta M C S) =
      (a.delta M C ({x} ∆ S) ^^ a.delta M C ({y} ∆ S)) := by
  have eq := congrArg M.logical (vis.mixed sep S)
  rw [(M.linear _ _).2,(M.linear _ _).2] at eq
  have swap (b c d e : Bool) : ((b ^^ c) ^^ (d ^^ e)) = ((b ^^ d) ^^ (c ^^ e)) := by
    cases b <;> cases c <;> cases d <;> cases e <;> rfl
  unfold delta
  rw [swap,eq,swap (M.logical (C ({x} ∆ S))) (a.ref ({x} ∆ S)),a.add,a.add,a.add]
  rw [← Bool.xor_assoc,← Bool.xor_assoc,← Bool.xor_assoc]
  cases a.ref {x} <;> cases a.ref {y} <;> cases a.ref S <;> simp

omit [DecidableEq E] in
theorem even_correct (hh : 1 ≤ h) (ok : M.CorrectAlone C m h)
    (kp : 0 < k) (le : k ≤ m) (lim : i+2*k ≤ n+1) :
    a.delta M C (a.band i (2*k)) = false := by
  have link : G.Linked h (a.band i (2*k)) := by
    rw [show 2*k = (2*k-1)+1 by omega]
    exact a.linked hh (by omega)
  unfold delta
  rw [(ok ⟨k,le,a.even lim⟩ link).2,Bool.xor_self]

theorem slide (hh : 1 ≤ h) (vis : Reads B C) (rad : a.RangeOn B h) (ok : M.CorrectAlone C (k+1) h)
    (short : h < 2*k+1) (lim : i+(2*k+1) ≤ n) :
    a.delta M C (a.band i (2*k+1)) = a.delta M C (a.band (i+1) (2*k+1)) := by
  have sep : ∀ e, a.v i ∈ B e → a.v (i+(2*k+1)) ∉ B e := by
    intro e x y
    have := rad e i (i+(2*k+1)) (by omega) lim x y
    omega
  have r := a.mixed (M := M) vis sep (a.band (i+1) (2*k))
  have right := a.last (show i+1+2*k ≤ n by omega)
  rw [show i+1+2*k = i+(2*k+1) by omega] at right
  rw [← right, ← a.head (show i+(2*k+1) ≤ n by omega),
      ← a.head (show i+2*k ≤ n by omega),show 2*k+1+1 = 2*(k+1) by omega,
      a.even_correct hh ok (by omega) le_rfl (by omega),
      a.even_correct hh ok (by omega) (by omega) (by omega)] at r
  simpa using r

omit [DecidableEq E] in
theorem start_value (hh : 1 ≤ h) (ok : M.CorrectAlone C (k+1) h) (lim : 2*k ≤ n) :
    a.delta M C (a.band 0 (2*k+1)) = false := by
  have path : G.Realizes (k+1) (a.band 0 (2*k+1)) (a.ref (a.band 0 (2*k+1))) := by
    rw [a.head (by omega),a.add]
    exact .step a.left (a.even (by omega))
  have exactness := ok ⟨_,le_rfl,path⟩ (a.linked hh (by omega))
  unfold delta
  rw [exactness.2,Bool.xor_self]

omit [DecidableEq E] in
theorem end_value (hh : 1 ≤ h) (ok : M.CorrectAlone C (k+1) h) (lim : i+2*k = n) :
    a.delta M C (a.band i (2*k+1)) = true := by
  have path : G.Realizes (k+1) (a.band i (2*k+1)) (!(a.ref (a.band i (2*k+1)))) := by
    rw [a.last lim.le,lim,a.add]
    have eq (b c : Bool) : (!(b ^^ c)) = ((!b) ^^ c) := by cases b <;> cases c <;> rfl
    rw [eq]
    exact .step a.right (a.even (by omega))
  have exactness := ok ⟨_,le_rfl,path⟩ (a.linked hh lim.le)
  unfold delta
  rw [exactness.2]
  cases a.ref (a.band i (2*k+1)) <;> rfl

include a in
/-- Exact correction of lone connected inputs forces diameter at least
2m-1 on any straight logical chain with at least 2m detectors. -/
theorem diameter (hh : 1 ≤ h) (vis : Reads B C) (rad : a.RangeOn B h) (ok : M.CorrectAlone C m h)
    (lim : 2*m ≤ n+1) : 2*m-1 ≤ h := by
  cases m with
  | zero => omega
  | succ k =>
    by_contra! bad
    have short : h < 2*k+1 := by omega
    have all (j : ℕ) (le : j+2*k ≤ n) : a.delta M C (a.band j (2*k+1)) = false := by
      induction j with
      | zero => exact a.start_value hh ok (by omega)
      | succ j ih =>
        rw [← a.slide hh vis rad ok short (by omega)]
        exact ih (by omega)
    have last := all (n-2*k) (by omega)
    rw [a.end_value hh ok (by omega)] at last
    contradiction

end Straight
end Predecoder.Graph
