module

public import Predecoder.Geometry

@[expose] public section

/-! Necessity of both parameters for arbitrary downstream behavior. -/
open scoped symmDiff
namespace Predecoder.Graph
variable {V : Type*} [DecidableEq V] {G : Graph V}
  {A : Finset V} {b : Bool} {m t h n : ℕ}

/-- Any later rule on nonempty residuals is allowed, with a mandatory bypass
on the empty input. The final prediction includes the frame. -/
def Robust (G : Graph V) (t : ℕ) (D : Encoder V) : Prop :=
  ∀ later : Finset V → Bool, later ∅ = false →
    ∀ {S b}, G.Cheap t S b → (later (D S).1 ^^ (D S).2) = b

theorem robust_iff_blank {D : Encoder V} : G.Robust t D ↔
    ∀ {S b}, G.Cheap t S b → D S = (∅,b) := by
  constructor
  · intro r S b p
    have e := r (fun _ => false) rfl p
    simp only [Bool.false_xor] at e
    have z : (D S).1 = ∅ := by
      by_contra ne
      have f := r (fun s => decide (s ≠ ∅)) (by simp) p
      simp [ne,e] at f
    exact Prod.ext z e
  · intro p later zero S b c
    rw [p c]
    simp [zero]

theorem singleton_pass (x : V) (bad : ∀ c, ¬G.Cheap m {x} c) :
    G.certify m h {x} = ({x},false) := by
  classical
  rw [certify]
  split
  · next p =>
      have chosen := p.choose_spec
      have eq : p.choose.1 = {x} := by
        obtain ⟨y,hy⟩ := chosen.linked.active
        have xy := Finset.mem_singleton.mp (chosen.sub hy)
        exact Finset.Subset.antisymm chosen.sub (Finset.singleton_subset_iff.mpr (xy ▸ hy))
      exact (bad _ (eq ▸ chosen.cert)).elim
  · rfl

/-- On a minimum logical path a prefix of length m+1 ≤ t
cannot have any cheaper explanation, even away from the path. -/
theorem prefix_witness (hd : G.Minimal (t+1+n)) (lo : t ≤ n) (lt : m < t)
    (a : G.Arm (t+1)) (r : G.Arm n) (meet : a.point (t+1) = r.point n)
    (flip : a.label (t+1) ≠ r.label n) :
    G.Cheap t {a.vertex (m+1)} (a.label (m+1)) ∧
      ∀ c, ¬G.Cheap m {a.vertex (m+1)} c := by
  have p : G.Realizes (m+1) {a.vertex (m+1)} (a.label (m+1)) := by
    simpa [Leg.point,a.start,← Finset.bot_eq_empty] using
      a.interval (Nat.zero_le (m+1)) (by omega)
  refine ⟨⟨_,lt,p⟩,?_⟩
  rintro c ⟨u,um,q⟩
  have same := hd.agree q p (by omega)
  have piece := a.interval (show m+1 ≤ t+1 by omega) le_rfl
  have q' : G.Realizes u (a.point (m+1)) (a.label (m+1)) := by
    simpa [Leg.point,same] using q
  have newPath := q'.add piece
  rw [symmDiff_symmDiff_cancel_left,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor,
    meet] at newPath
  have other : G.Realizes n (r.point n) (r.label n) := by
    simpa [Leg.point,r.start,← Finset.bot_eq_empty] using r.interval (Nat.zero_le n) le_rfl
  exact flip (hd.agree newPath other (by omega))

theorem robust_iff (hd : G.Minimal (t+1+n)) (lo : t ≤ n) (hi : n ≤ t+1) (hm : 1 ≤ m) (mt : m ≤ t) (hh : 1 ≤ h)
    (left : G.Arm (t+1)) (right : G.Arm n) (meet : left.point (t+1) = right.point n)
    (flip : left.label (t+1) ≠ right.label n) :
    G.Robust t (G.certify m h) ↔ m = t ∧ t ≤ h := by
  rw [robust_iff_blank]
  constructor
  · intro ok
    constructor
    · by_contra ne
      obtain ⟨p,bad⟩ := prefix_witness hd lo (show m < t by omega) left right meet flip
      have := ok p
      rw [singleton_pass _ bad] at this
      simp at this
    · by_contra! small
      have one : G.Removes 1 h (G.certify m h) := by
        rintro A b S ⟨u,le,r⟩
        exact certify_clears mt (hd.sound (by omega)) ⟨u,le.trans hm,r⟩
      obtain ⟨S,T,b,c,i,j,hs,ht,si,tj,_,ne⟩ :=
        collision one hh left right (by omega) meet flip
      have low : threshold 1 h (t+1) ≤ t := by
        have hi : threshold 1 h (t+1) ≤ t+1 := threshold_le.mpr (Nat.le_add_right _ _)
        have eq := (threshold_full (t := t) (l := h) (le_refl 1)).not.mpr small.not_ge
        omega
      have l := ok ⟨i,si.trans low,hs⟩
      have r := ok ⟨j,tj.trans low,ht⟩
      simp [l,r] at ne
  · rintro ⟨rfl,th⟩ S b ⟨w,wt,p⟩
    exact Sparse.certified (hd.sound (by omega)) th (.small p wt)

end Predecoder.Graph
