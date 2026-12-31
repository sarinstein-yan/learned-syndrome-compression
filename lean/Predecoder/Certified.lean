module

public import Predecoder.Threshold

@[expose] public section

/-! The general reduction works for *any* separated family of groups having
small exact certificates. Connectivity is needed only for mandatory removal. -/
open scoped symmDiff
namespace Predecoder.Graph
variable {V : Type*} [DecidableEq V] {G : Graph V}
  {S T A B C R : Finset V} {b c f : Bool} {w k h t m : ℕ}

def Cheap (G : Graph V) (m : ℕ) (A : Finset V) (b : Bool) : Prop :=
  ∃ u ≤ m, G.Realizes u A b

theorem Cheap.unique (hd : G.Sound t) (mt : m ≤ t)
    (p : G.Cheap m A b) (q : G.Cheap m A c) : b = c := by
  obtain ⟨u,um,r⟩ := p
  obtain ⟨v,vm,s⟩ := q
  exact hd.agree r s (by omega)

/-- A connected nonempty event set cannot be split across a separation. -/
structure Linked (G : Graph V) (h : ℕ) (A : Finset V) : Prop where
  active : A.Nonempty
  side : ∀ {B C}, G.Far h B C → A ⊆ B ∪ C → A ⊆ B ∨ A ⊆ C

/-- The union, frame and number of separated groups with exact certificates. -/
inductive Bundle (G : Graph V) (m h : ℕ) : Finset V → Bool → ℕ → Prop
  | nil : Bundle G m h ∅ false 0
  | cons {a b s f k} : G.Cheap m a b → a.Nonempty → G.Far h a s →
      Bundle G m h s f k → Bundle G m h (a ∪ s) (b ^^ f) (k+1)

theorem Bundle.pop (p : G.Bundle m h C f k) {y : V} (hy : y ∈ C) :
    ∃ a b s g j, G.Cheap m a b ∧ y ∈ a ∧ G.Far h a s ∧ G.Bundle m h s g j ∧
      C = a ∪ s ∧ f = (b ^^ g) ∧ k = j+1 := by
  induction p with
  | nil => simp at hy
  | @cons u e r l i he hne hf p ih =>
    rcases Finset.mem_union.mp hy with hy|hy
    · exact ⟨u,e,r,l,i,he,hy,hf,p,rfl,rfl,rfl⟩
    · obtain ⟨a,b,s,g,j,ha,ya,far,pk,rfl,rfl,rfl⟩ := ih hy
      have ua := hf.sub (Finset.Subset.refl _) (Finset.subset_union_left (s₂ := s))
      have us := hf.sub (Finset.Subset.refl _) (Finset.subset_union_right (s₁ := a))
      refine ⟨a,b,u ∪ s,e ^^ g,j+1,ha,ya,(ua.union far.swap).swap,
        .cons he hne us pk,?_,?_,rfl⟩
      · ac_rfl
      · rw [← Bool.xor_assoc, Bool.xor_comm e b, Bool.xor_assoc]

private theorem cancel (a b c : Finset V) : (a ∆ b) ∆ (c ∆ a ∆ b) = c := by
  rw [symmDiff_assoc c a b,symmDiff_comm c, symmDiff_symmDiff_cancel_left]

/-- Open trails pay for new groups. With empty remainder, expose one group
as a temporary remainder, so that the same induction proves label agreement. -/
theorem reduce_bundle (hd : G.Sound t) (mt : m ≤ t)
    (hs : G.Realizes w (R ∆ C) b) (hw : capacity m h w ≤ t)
    (pk : G.Bundle m h C f k) (far : G.Far h R C) :
    G.Cheap (capacity m h w) R (b ^^ f) := by
  induction size : w+k using Nat.strong_induction_on generalizing w k b C R f with
  | ind size ih =>
    rcases R.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · have hc : G.Realizes w C b := by simpa [← Finset.bot_eq_empty] using hs
      cases pk with
      | nil => exact ⟨w,Nat.le_add_right _ _,by simpa using hc⟩
      | @cons a l s e j cert _ sep tail =>
        rw [← Finset.symmDiff_eq_union sep.disj] at hc
        obtain ⟨u,ut,r⟩ := ih (w+j) (by omega) hc hw tail sep rfl
        obtain ⟨v,vm,ca⟩ := cert
        have eq := hd.agree r ca (by omega)
        have zero : (b ^^ (l ^^ e)) = false := by
          cases b <;> cases l <;> cases e <;> first | rfl | contradiction
        rw [zero]
        exact ⟨0,Nat.zero_le _,.nil⟩
    have nx := Finset.disjoint_left.mp far.disj hx
    obtain ⟨P,g,n,xp,sub,sz,near,pos,le,hp,rem⟩ :=
      hs.segment (Finset.mem_symmDiff.mpr (.inl ⟨hx,nx⟩))
    rw [symmDiff_right_comm] at rem
    have smaller : capacity m h (w-n) ≤ t := (capacity_mono (Nat.sub_le w n)).trans hw
    by_cases dis : Disjoint P C
    · have ss : R ∆ P ⊆ R := by
        intro z hz
        rcases Finset.mem_symmDiff.mp hz with ⟨zr,_⟩|⟨zp,zr⟩
        · exact zr
        · have := Finset.mem_symmDiff.mp (sub zp)
          have := Finset.disjoint_left.mp dis zp
          tauto
      obtain ⟨u,ul,hr⟩ := ih (w-n+k) (by omega) rem smaller pk
        (far.sub ss (Finset.Subset.refl _)) rfl
      have total := hp.add hr
      rw [symmDiff_comm R P, symmDiff_symmDiff_cancel_left] at total
      have cost := Nat.mul_le_mul_right m (Nat.div_le_div_right (c := h+1) (Nat.sub_le w n))
      refine ⟨n+u,by unfold capacity at *; omega,?_⟩
      have eq : (g ^^ ((b ^^ g) ^^ f)) = (b ^^ f) := by
        cases g <;> cases b <;> cases f <;> rfl
      rwa [eq] at total
    · obtain ⟨y,yp,yc⟩ := Finset.not_disjoint_iff.mp dis
      have pay : h+1 ≤ n := (far x hx y yc).trans_le (near y yp)
      obtain ⟨a,l,s,e,j,he,ya,sep,tail,rfl,rfl,rfl⟩ := pk.pop yc
      have yx : y ≠ x := by rintro rfl; contradiction
      have ss : R ∆ P ∆ a ⊆ R ∪ a := by
        intro v hv
        have aux (vp : v ∈ P) : v ∈ R ∪ a := by
          by_cases vx : v = x
          · exact vx.symm ▸ Finset.mem_union_left _ hx
          · have vy := small_other sz xp vp yp vx yx
            exact vy.symm ▸ Finset.mem_union_right _ ya
        rcases Finset.mem_symmDiff.mp hv with ⟨u,_⟩|⟨va,_⟩
        · rcases Finset.mem_symmDiff.mp u with ⟨vr,_⟩|⟨vp,_⟩
          · exact Finset.mem_union_left _ vr
          · exact aux vp
        · exact Finset.mem_union_right _ va
      have fs : G.Far h R s := far.sub (Finset.Subset.refl _) Finset.subset_union_right
      have fs' := (fs.union sep).sub ss (Finset.Subset.refl _)
      rw [← Finset.symmDiff_eq_union sep.disj, ← symmDiff_assoc] at rem
      obtain ⟨u,ul,hr⟩ := ih (w-n+j) (by omega) rem smaller tail fs' rfl
      obtain ⟨v,vm,ca⟩ := he
      have total := (hp.add ca).add hr
      rw [cancel] at total
      have cost := capacity_pay (m := m) pay le
      refine ⟨n+v+u,by omega,?_⟩
      have eq : ((g ^^ l) ^^ ((b ^^ g) ^^ e)) = (b ^^ (l ^^ e)) := by
        cases g <;> cases l <;> cases b <;> cases e <;> rfl
      rwa [eq] at total

/-- Permitted actions for the matching guarantee. -/
def OnlyCheap (G : Graph V) (m h : ℕ) (D : Encoder V) : Prop :=
  ∀ S, ∃ C k, G.Bundle m h C (D S).2 k ∧ G.Far h (D S).1 C ∧ S = (D S).1 ∆ C

/-- Compulsory action on isolated connected inputs with a certificate. -/
def Removes (G : Graph V) (m h : ℕ) (D : Encoder V) : Prop :=
  ∀ {A b S}, G.Cheap m A b → G.Linked h A → G.Far h A S →
    D (A ∆ S) = ((D S).1,b ^^ (D S).2)

theorem representative (hd : G.Sound t) (mt : m ≤ t)
    {D : Encoder V} (rule : G.OnlyCheap m h D)
    (hs : G.Realizes w S b) (hw : w < threshold m h (t+1)) :
    G.Cheap t (D S).1 (b ^^ (D S).2) := by
  obtain ⟨C,k,p,far,eq⟩ := rule S
  have cap : capacity m h w ≤ t := Nat.le_of_lt_succ
    (lt_of_not_ge (fun le => hw.not_ge (threshold_le.mpr le)))
  have hs' : G.Realizes w ((D S).1 ∆ C) b := eq ▸ hs
  obtain ⟨u,ul,r⟩ := reduce_bundle hd mt hs' cap p far
  exact ⟨u,ul.trans cap,r⟩

theorem matching (hd : G.Sound t) (mt : m ≤ t)
    {D : Encoder V} (rule : G.OnlyCheap m h D)
    (hs : G.Realizes w S b) (hw : w < threshold m h (t+1))
    (mw : G.Minimum (D S).1 c) : c = (b ^^ (D S).2) := by
  obtain ⟨u,ut,r⟩ := representative hd mt rule hs hw
  obtain ⟨v,hv,least⟩ := mw
  have := least r
  exact hd.agree hv r (by omega)

end Predecoder.Graph
