module

public import Predecoder.Incidence

@[expose] public section
open scoped symmDiff
namespace Predecoder.Graph
variable {V : Type*} [DecidableEq V] {G : Graph V} {d n k t : ℕ}

/-- No undetected logical operator shorter than d. -/
def Minimal (G : Graph V) (d : ℕ) : Prop :=
  ∀ {w b}, G.Realizes w ∅ b → w < d → b = false

theorem Minimal.sound (hd : G.Minimal d) (le : 2*t < d) : G.Sound t :=
  fun r h => hd r (lt_of_le_of_lt h le)

theorem Minimal.agree (hd : G.Minimal d) {S : Finset V} {a b : Bool}
    (p : G.Realizes n S a) (q : G.Realizes k S b) (lt : n+k < d) : a = b := by
  have r := p.add q
  rw [symmDiff_self,Finset.bot_eq_empty] at r
  have z := hd r lt
  cases a <;> cases b <;> simp_all

namespace Leg
variable (a : G.Leg n) (r : G.Leg k)

theorem full : G.Realizes n (a.point n) (a.label n) := by
  simpa [point,a.start,← Finset.bot_eq_empty] using a.interval (Nat.zero_le n) le_rfl

/-- Exchange a segment of a minimum open logical operator with a hypothetical
shortcut. The segment plus shortcut is too short to carry a logical flip. -/
theorem geodesic (hd : G.Minimal (n+k)) (paths : G.Paths t)
    (meet : a.point n = r.point k) (flip : a.label n ≠ r.label k)
    (len : n ≤ t+1) (lower : 2*t < n+k)
    (i j : ℕ) (hi : 0 < i) (ij : i ≤ j) (jn : j ≤ n) :
    j-i ≤ G.dist (a.vertex i) (a.vertex j) := by
  by_contra! short
  obtain ⟨b,u,le,q⟩ := paths.route (x := a.vertex i) (y := a.vertex j) (by omega)
  have atPts : G.Realizes u (a.point i ∆ a.point j) b := by
    simpa [point,hi.ne',show j ≠ 0 by omega] using q
  have eq := hd.agree atPts (a.interval ij jn) (by omega)
  have left : G.Realizes i (a.point i) (a.label i) := by
    simpa [point,a.start,← Finset.bot_eq_empty] using a.interval (Nat.zero_le i) (by omega)
  have p := (left.add atPts).add (a.interval jn le_rfl)
  rw [symmDiff_symmDiff_cancel_left,symmDiff_symmDiff_cancel_left,meet,eq,
    ← Bool.xor_assoc (a.label i) (a.label i),Bool.xor_self,Bool.false_xor,← Bool.xor_assoc,
    Bool.xor_self,Bool.false_xor] at p
  exact flip (hd.agree p r.full (by omega))

end Leg

theorem open_path (hd : G.Minimal (t+1+n)) (paths : G.Paths t)
    (l : G.Leg (t+1)) (r : G.Leg n) (lo : t ≤ n) (hi : n ≤ t+1)
    (meet : l.point (t+1) = r.point n) (flip : l.label (t+1) ≠ r.label n) :
    ∃ a : G.Arm (t+1), ∃ b : G.Arm n, a.toLeg = l ∧ b.toLeg = r ∧
      a.point (t+1) = b.point n ∧ a.label (t+1) ≠ b.label n := by
  have rev : G.Minimal (n+(t+1)) := by rwa [Nat.add_comm]
  exact ⟨⟨l,l.geodesic r hd paths meet flip le_rfl (by omega)⟩,
    ⟨r,r.geodesic l rev paths meet.symm flip.symm hi (by omega)⟩,rfl,rfl,meet,flip⟩

end Predecoder.Graph
