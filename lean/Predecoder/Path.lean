module

public import Predecoder.Diameter
public import Predecoder.Geometry

@[expose] public section
open scoped symmDiff
namespace Predecoder.Graph
variable {V E : Type*} [DecidableEq V] {G : Graph V} {n k t m h : ℕ}

/-- A simple chain of n+2 edges between boundaries. The label up to
detector i is pre i. The last edge makes the total label one. -/
structure Chain (G : Graph V) (n : ℕ) where
  v : ℕ → V
  pre : ℕ → Bool
  simple : ∀ i j, i < j → j ≤ n → v i ≠ v j
  left : G.edge {v 0} (pre 0)
  right : G.edge {v n} (!(pre n))
  step : ∀ i < n, G.edge ({v i} ∆ {v (i+1)}) (pre i ^^ pre (i+1))

namespace Chain
variable (a : G.Chain n)
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

noncomputable def value (x : V) : Bool := by
  classical
  exact if e : ∃ j ≤ n, a.v j = x then a.pre e.choose else false

theorem on_path (i : ℕ) (le : i ≤ n) : a.value (a.v i) = a.pre i := by
  have e : ∃ j ≤ n, a.v j = a.v i := ⟨i,le,rfl⟩
  rw [value,dite_eq_left e]
  obtain ⟨hi,eq⟩ := e.choose_spec
  rcases lt_trichotomy e.choose i with l|l|l
  · exact (a.simple _ _ l le eq).elim
  · exact congrArg a.pre l
  · exact (a.simple _ _ l hi eq.symm).elim

noncomputable def parity (A : Finset V) := A.fold Bool.xor false a.value

theorem linear (A B : Finset V) : a.parity (A ∆ B) = (a.parity A ^^ a.parity B) := by
  have add {S T : Finset V} (dis : Disjoint S T) :
      a.parity (S ∪ T) = (a.parity S ^^ a.parity T) := by
    have e := Finset.fold_disjUnion (op := Bool.xor) (b₁ := false) (b₂ := false)
      (f := a.value) dis
    rwa [Finset.disjUnion_eq_union,Bool.xor_self] at e
  have dis : Disjoint (A \ B) (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro i ia ib
    exact (Finset.mem_sdiff.mp ia).2 (Finset.mem_sdiff.mp ib).1
  have l := add (Finset.disjoint_sdiff_inter A B)
  have r := add (Finset.disjoint_sdiff_inter B A)
  rw [Finset.sdiff_union_inter] at l
  rw [Finset.sdiff_union_inter,Finset.inter_comm] at r
  rw [Finset.symmDiff_def,add dis,l,r]
  cases a.parity (A \ B) <;> cases a.parity (B \ A) <;>
    cases a.parity (A ∩ B) <;> rfl

theorem single (i : ℕ) (le : i ≤ n) : a.parity {a.v i} = a.pre i := by
  simp [parity,a.on_path i le]

noncomputable def straight : G.Straight n where
  v := a.v
  ref := a.parity
  add := a.linear
  simple := a.simple
  left := by rw [a.single _ (Nat.zero_le _)]; exact a.left
  right := by rw [a.single _ le_rfl]; exact a.right
  step := by
    intro i le
    rw [a.linear,a.single _ le.le,a.single _ le]
    exact a.step i le

def front (len : k ≤ n+1) : G.Leg k where
  vertex i := a.v (i-1)
  label i := if i = 0 then false else a.pre (i-1)
  start := rfl
  step := by
    intro i lt
    cases i with
    | zero => simpa [← Finset.bot_eq_empty] using a.left
    | succ i => simpa using a.step i (by omega)

def back (len : k ≤ n+1) : G.Leg k where
  vertex i := a.v (n+1-i)
  label i := if i = 0 then false else !(a.pre (n+1-i))
  start := rfl
  step := by
    intro i lt
    cases i with
    | zero => simpa [← Finset.bot_eq_empty] using a.right
    | succ i =>
      have r := a.step (n-(i+1)) (by omega)
      rw [show n-(i+1)+1 = n-i by omega,symmDiff_comm] at r
      have swap (b c : Bool) : ((!b) ^^ (!c)) = (c ^^ b) := by cases b <;> cases c <;> rfl
      simpa [swap] using r

/-- Both conclusions about a network follow from one shortest open path.
No additive reference, geodesicity or lower bound on the range is supplied. -/
theorem field [DecidableEq E] {B : E → Finset V} {C : Finset V → Finset E}
    {M : G.Sites E} (hd : G.Minimal (n+2)) (size : 2*t < n+2) (top : n+2 ≤ 2*t+2)
    (paths : G.Paths t) (hm : 1 ≤ m) (mt : m ≤ t) (hh : 1 ≤ h)
    (vis : Reads B C) (blank : C ∅ = ∅) (ok : M.CorrectAlone C m h)
    (rad : ∀ e i j, i ≤ j → j ≤ n → a.v i ∈ B e → a.v j ∈ B e → j-i ≤ h) :
    2*m-1 ≤ h ∧ threshold m h (t+1) ∈ G.Budgets (M.network C) := by
  have diam := a.straight.diameter hh vis rad ok (by omega)
  refine ⟨diam,?_⟩
  let k := n+1-t
  have kt : t ≤ k := by unfold k; omega
  have kn : k ≤ t+1 := by unfold k; omega
  have eq : n+1-k = t := by unfold k; omega
  have kp : k ≠ 0 := by omega
  have min' : G.Minimal (t+1+k) := by rwa [show t+1+k = n+2 by omega]
  let l := a.front (by omega : t+1 ≤ n+1)
  let r := a.back (by omega : k ≤ n+1)
  have meet : l.point (t+1) = r.point k := by simp [Leg.point,l,r,front,back,kp,eq]
  have diff : l.label (t+1) ≠ r.label k := by simp [l,r,front,back,kp,eq]
  obtain ⟨⟨_,gl⟩,⟨_,gr⟩,rfl,rfl,endpt,flip⟩ := open_path min' paths l r kt kn meet diff
  refine Sites.network_bound vis blank ok (by omega) _ _ kn ?_ ?_ endpt flip
  · intro e i j pi ij jn x y
    have := rad e (i-1) (j-1) (by omega) (by omega) x y
    omega
  · intro e i j pi ij jn x y
    have := rad e (n+1-j) (n+1-i) (by omega) (by omega) y x
    omega

end Chain
end Predecoder.Graph
