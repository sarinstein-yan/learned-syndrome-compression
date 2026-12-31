module

public import Predecoder.Interface

@[expose] public section

/-! Unit-cost decoding multigraph. An edge is specified by its detector
support and logical bit. The inductive closure allows repeated edges:
cancelling equal pairs only decreases cost. -/
open scoped symmDiff
namespace Predecoder

structure Graph (V : Type*) where
  edge : Finset V → Bool → Prop
  size : ∀ {a b}, edge a b → a.card ≤ 2
  dist : V → V → ℕ
  self : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z
  hop : ∀ {a b}, edge a b → ∀ x ∈ a, ∀ y ∈ a, dist x y ≤ 1

namespace Graph
variable {V : Type*} [DecidableEq V] {G : Graph V}
  {S T U A B C : Finset V} {b c d : Bool} {w k h t : ℕ}

/-- Graph histories with their exact number of traversals, syndrome and label. -/
inductive Realizes (G : Graph V) : ℕ → Finset V → Bool → Prop
  | nil : Realizes G 0 ∅ false
  | step {a b w s f} : G.edge a b → Realizes G w s f →
      Realizes G (w+1) (a ∆ s) (b ^^ f)

/-- All undetected histories of cost at most 2t are logically trivial. -/
def Sound (G : Graph V) (t : ℕ) : Prop :=
  ∀ {n f}, G.Realizes n ∅ f → n ≤ 2*t → f = false

def Far (G : Graph V) (h : ℕ) (A B : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, h < G.dist x y

omit [DecidableEq V] in
theorem Far.swap (hf : G.Far h A B) : G.Far h B A := by
  intro y hy x hx
  rw [G.symm]
  exact hf x hx y hy

omit [DecidableEq V] in
theorem Far.disj (hf : G.Far h A B) : Disjoint A B := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hx'
  simpa [G.self] using hf x hx x hx'

omit [DecidableEq V] in
theorem Far.sub (hf : G.Far h A B) (hs : S ⊆ A) (ht : T ⊆ B) : G.Far h S T :=
  fun x hx y hy => hf x (hs hx) y (ht hy)

theorem Far.union (f : G.Far h A C) (g : G.Far h B C) : G.Far h (A ∪ B) C := by
  intro x hx y hy
  rcases Finset.mem_union.mp hx with ha|hb
  · exact f x ha y hy
  · exact g x hb y hy

theorem small_other (hs : S.card ≤ 2) {x y z : V} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (yx : y ≠ x) (zx : z ≠ x) : y = z := by
  have h1 : (S.erase x).card ≤ 1 := by rw [Finset.card_erase_of_mem hx]; omega
  exact Finset.card_le_one.mp h1 y (Finset.mem_erase.mpr ⟨yx,hy⟩)
    z (Finset.mem_erase.mpr ⟨zx,hz⟩)

theorem Realizes.one (he : G.edge A b) : G.Realizes 1 A b := by
  simpa [← Finset.bot_eq_empty] using Realizes.step he Realizes.nil

theorem Realizes.add (hs : G.Realizes w S b) (ht : G.Realizes k T c) :
    G.Realizes (w+k) (S ∆ T) (b ^^ c) := by
  induction hs with
  | nil => simpa [← Finset.bot_eq_empty] using ht
  | step e _ ih =>
    rw [Nat.succ_add, symmDiff_assoc, Bool.xor_assoc]
    exact .step e ih

theorem Sound.agree (hd : G.Sound t) (hs : G.Realizes w S b)
    (ht : G.Realizes k S c) (h : w+k ≤ 2*t) : b = c := by
  have a := hs.add ht
  rw [symmDiff_self, Finset.bot_eq_empty] at a
  have f := hd a h
  cases b <;> cases c <;> simp_all

/-- An exposed event has an incident edge which can be removed first. -/
theorem Realizes.pick (hs : G.Realizes w S b) {x : V} (hx : x ∈ S) :
    ∃ a f n, G.edge a f ∧ x ∈ a ∧ w = n+1 ∧ G.Realizes n (S ∆ a) (b ^^ f) := by
  induction hs with
  | nil => simp at hx
  | @step e g m s l he hr ih =>
    rcases Finset.mem_symmDiff.mp hx with ⟨h,_⟩|⟨h,_⟩
    · refine ⟨e,g,m,he,h,rfl,?_⟩
      rw [symmDiff_comm e s, symmDiff_symmDiff_cancel_right]
      simpa [Bool.xor_comm g l, ← Bool.xor_assoc] using hr
    · obtain ⟨a,f,n,ha,xa,rfl,rec⟩ := ih h
      exact ⟨a,f,n+1,ha,xa,rfl,by
        rw [symmDiff_assoc, Bool.xor_assoc]
        exact .step he rec⟩

/-- Follow edges from an exposed event until reaching another exposed event
or a boundary. The returned segment consumes disjoint traversal occurrences. -/
theorem Realizes.segment (hs : G.Realizes w S b) {x : V} (hx : x ∈ S) :
    ∃ P f n, x ∈ P ∧ P ⊆ S ∧ P.card ≤ 2 ∧ (∀ y ∈ P, G.dist x y ≤ n) ∧
      0 < n ∧ n ≤ w ∧ G.Realizes n P f ∧ G.Realizes (w-n) (S ∆ P) (b ^^ f) := by
  induction w using Nat.strong_induction_on generalizing x S b with
  | ind w ih =>
    obtain ⟨a,g,m,he,xa,rfl,hr⟩ := hs.pick hx
    by_cases sub : a ⊆ S
    · exact ⟨a,g,1,xa,sub,G.size he,G.hop he x xa,by omega,by omega,.one he,
        by simpa using hr⟩
    obtain ⟨y,ya,ys⟩ := Finset.not_subset.mp sub
    have xy : x ≠ y := by rintro rfl; contradiction
    have ym : y ∈ S ∆ a := Finset.mem_symmDiff.mpr (.inr ⟨ya,ys⟩)
    obtain ⟨P,f,n,yp,ps,sz,near,pos,le,hp,rem⟩ := ih m (by omega) hr ym
    have xnp : x ∉ P := by
      intro h
      have := Finset.mem_symmDiff.mp (ps h)
      tauto
    have side {z} (za : z ∈ a) (zp : z ∉ P) : z = x := by
      by_contra ne
      exact zp ((small_other (G.size he) xa ya za xy.symm ne) ▸ yp)
    have toS : a ∆ P ⊆ S := by
      intro z hz
      rcases Finset.mem_symmDiff.mp hz with ⟨za,zp⟩|⟨zp,za⟩
      · exact (side za zp).symm ▸ hx
      · have zh := Finset.mem_symmDiff.mp (ps zp)
        tauto
    have sz' : (a ∆ P).card ≤ 2 := by
      have ss : a ∆ P ⊆ insert x (P.erase y) := by
        intro z hz
        rcases Finset.mem_symmDiff.mp hz with ⟨za,zp⟩|⟨zp,za⟩
        · exact Finset.mem_insert.mpr (.inl (side za zp))
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr
            ⟨by rintro rfl; contradiction,zp⟩))
      have u := Finset.card_le_card ss
      have v := Finset.card_insert_le x (P.erase y)
      rw [Finset.card_erase_of_mem yp] at v
      omega
    refine ⟨a ∆ P,g ^^ f,n+1,Finset.mem_symmDiff.mpr (.inl ⟨xa,xnp⟩),toS,sz',
      ?_,by omega,by omega,.step he hp,?_⟩
    · intro z hz
      rcases Finset.mem_symmDiff.mp hz with ⟨za,_⟩|⟨zp,_⟩
      · exact (G.hop he x xa z za).trans (by omega)
      · have := G.tri x y z
        have := G.hop he x xa y ya
        have := near z zp
        omega
    · rw [Nat.add_sub_add_right, ← symmDiff_assoc, ← Bool.xor_assoc]
      exact rem

end Graph
end Predecoder
