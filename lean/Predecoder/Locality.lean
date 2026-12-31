module

public import Predecoder.Graph

@[expose] public section

open scoped symmDiff
namespace Predecoder.Graph
variable {V : Type*} [DecidableEq V] {G : Graph V}
  {S T A C R : Finset V} {b c f : Bool} {w k h t : ℕ}

/-- The observed residual and the additional logical frame. -/
abbrev Encoder (V : Type*) := Finset V → Finset V × Bool
/-- A minimum-cost residual explanation. -/
def Minimum (G : Graph V) (R : Finset V) (b : Bool) : Prop :=
  ∃ n, G.Realizes n R b ∧ ∀ {m c}, G.Realizes m R c → n ≤ m

theorem minimum_exists (hs : G.Realizes w S b) : ∃ c, G.Minimum S c := by
  classical
  have ex : ∃ n, ∃ a, G.Realizes n S a := ⟨w,b,hs⟩
  obtain ⟨a,ha⟩ := Nat.find_spec ex
  exact ⟨a,Nat.find ex,ha,fun {_ c} r => Nat.find_min' ex ⟨c,r⟩⟩

/-- Feasible collision budgets for residual-only prediction. -/
def Budgets (G : Graph V) (D : Encoder V) : Set ℕ := {n |
  ∃ S T b c w k, G.Realizes w S b ∧ G.Realizes k T c ∧
    w ≤ n ∧ k ≤ n ∧ (D S).1 = (D T).1 ∧ (b ^^ (D S).2) ≠ (c ^^ (D T).2)}

/-- Each index i counts hops from the unmeasured boundary. The cumulative
logical labels telescope, and position zero has empty measured support. -/
structure Leg (G : Graph V) (n : ℕ) where
  vertex : ℕ → V
  label : ℕ → Bool
  start : label 0 = false
  step : ∀ i < n, G.edge
    ((if i = 0 then ∅ else {vertex i}) ∆ {vertex (i+1)}) (label i ^^ label (i+1))


namespace Leg
variable {N : ℕ} (a : G.Leg N)
def point (i : ℕ) : Finset V := if i = 0 then ∅ else {a.vertex i}
theorem pt {i : ℕ} {x : V} (m : x ∈ a.point i) : 0 < i ∧ x = a.vertex i := by
  unfold point at m
  split at m
  · simp at m
  · exact ⟨by omega, Finset.mem_singleton.mp m⟩

theorem edge {i : ℕ} (hi : i < N) :
    G.edge (a.point i ∆ a.point (i+1)) (a.label i ^^ a.label (i+1)) := by
  simpa only [point,Nat.succ_ne_zero,↓reduceIte] using a.step i hi

theorem interval {i j : ℕ} (ij : i ≤ j) (jn : j ≤ N) :
    G.Realizes (j-i) (a.point i ∆ a.point j) (a.label i ^^ a.label j) := by
  induction j, ij using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,symmDiff_self,Finset.bot_eq_empty,Bool.xor_self]
    exact .nil
  | succ j ij ih =>
    have r := (ih (by omega)).add (Realizes.one (a.edge (by omega : j < N)))
    rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left, Bool.xor_assoc] at r
    have eq (b c : Bool) : (b ^^ (b ^^ c)) = c := by cases b <;> cases c <;> rfl
    rw [eq] at r
    rwa [show j+1-i = j-i+1 by omega]


end Leg
structure Arm (G : Graph V) (n : ℕ) extends G.Leg n where
  geodesic : ∀ i j, 0 < i → i ≤ j → j ≤ n → j-i ≤ G.dist (vertex i) (vertex j)

namespace Arm
variable {N : ℕ} (a : G.Arm N)
def Late (i : ℕ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ j, 0 < j ∧ i ≤ j ∧ j ≤ N ∧ x = a.vertex j

end Arm
end Predecoder.Graph
