module

public import Predecoder.Interface
public import Mathlib.Data.Finset.Card

@[expose] public section
open scoped symmDiff
namespace Predecoder.Channel
variable {H M R : Type*} [Fintype H] [DecidableEq M] (w : H → ℕ)
  (s : H → M) (o : H → Bool)

omit [DecidableEq M] in
theorem zero_risk (none : ∀ n, ¬Collision w s o n) (P : H → ℝ) (nn : ∀ i, 0 ≤ P i) :
    optimal s o P = 0 := by
  classical
  let D := fun m => if ∃ i, s i = m ∧ o i = true then (1:ℝ) else 0
  have ok : Valid D := by intro m; unfold D; split <;> simp
  have perfect : risk s o P D = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases b : o i = true
    · simp [D,b,loss,show ∃ j, s j = s i ∧ o j = true from ⟨i,rfl,b⟩]
    have h : ¬∃ j, s j = s i ∧ o j = true := by
      rintro ⟨j,e,v⟩
      exact none _ ⟨i,j,le_max_left _ _,le_max_right _ _,e.symm,fun f => b (f.trans v)⟩
    simp [D,b,h,loss]
  have lb : (0:ℝ) ∈ lowerBounds {r | ∃ f, Valid f ∧ risk s o P f = r} := by
    rintro _ ⟨f,hf,rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (nn i) (loss_mem hf _ _).1
  exact le_antisymm (csInf_le ⟨_,lb⟩ ⟨D,ok,perfect⟩) (le_csInf ⟨_,D,ok,perfect⟩ lb)

omit [Fintype H] [DecidableEq M] in
theorem compressed (r : M → R) (f : M → Bool) {n : ℕ} (h : Collision w s o n) :
    Collision w (fun i => (r (s i), f (s i))) o n ∧
    Collision w (r ∘ s) (fun i => o i ^^ f (s i)) n := by
  obtain ⟨i,j,a,b,e,v⟩ := h
  refine ⟨⟨i,j,a,b,by dsimp; rw [e],v⟩,⟨i,j,a,b,congrArg r e,?_⟩⟩
  dsimp
  rw [e]
  cases f (s j) <;> simpa using v

omit [Fintype H] in
/-- A physical history can be split on any subset of its active locations.
At a shared location composition must stay in the allowed alphabet (including
identity). The difference hypothesis needs this only for equal records. -/
theorem record_order {I V : Type*} [DecidableEq V] [DecidableEq I]
    (sites : H → Finset I) (record : H → Finset V) (flip : H → Bool)
    (diff : ∀ i j, record i = record j → flip i ≠ flip j →
      ∃ k, record k = ∅ ∧ flip k = true ∧ sites k ⊆ sites i ∪ sites j)
    (split : ∀ i, ∀ A ⊆ sites i, ∃ j k, sites j = A ∧ sites k = sites i \ A ∧
      record i = record j ∆ record k ∧ flip i = (flip j ^^ flip k))
    {d : ℕ} (distance : IsLeast {n | ∃ i, record i = ∅ ∧ flip i = true ∧
      (sites i).card = n} d) :
    Order (fun i => (sites i).card) record flip ((d+1)/2) := by
  constructor
  · obtain ⟨i,e,v,sz⟩ := distance.1
    obtain ⟨A,sub,card⟩ := Finset.exists_subset_card_eq
      (s := sites i) (n := d/2) (by omega)
    obtain ⟨j,k,l,r,h,b⟩ := split i A sub
    rw [e] at h
    rw [v] at b
    refine ⟨j,k,by dsimp; rw [l];omega,by dsimp; rw [r,Finset.card_sdiff_of_subset sub];omega,?_,?_⟩
    · have := congrArg (fun T => T ∆ record k) h
      simpa [← Finset.bot_eq_empty] using this.symm
    · intro eq
      simp [eq] at b
  · rintro n ⟨i,j,a,b,e,v⟩
    obtain ⟨k,h,z,sub⟩ := diff i j e v
    dsimp at a b
    have le := distance.2 (show ∃ u, record u = ∅ ∧ flip u = true ∧
      (sites u).card = (sites k).card from ⟨k,h,z,rfl⟩)
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega

omit [Fintype H] [DecidableEq M] in
/-- With a fixed encoder and residual-only decoder, the first pipeline
failure comes no later than the first residual collision, and neither
interface can improve the full record order. -/
theorem ordering (r : M → R) (f : M → Bool) (dec : R → Bool) {u v z p : ℕ}
    (raw : Order w s o u)
    (rf : Order w (fun i => (r (s i), f (s i))) o v)
    (res : Order w (r ∘ s) (fun i => o i ^^ f (s i)) z)
    (pipe : IsLeast {n | ∃ i, w i ≤ n ∧ dec (r (s i)) ≠ (o i ^^ f (s i))} p) :
    p ≤ z ∧ z ≤ v ∧ v ≤ u := by
  refine ⟨pipe.2 ?_,res.2 ?_,rf.2 (compressed w s o r f raw.1).1⟩
  · obtain ⟨i,j,a,b,e,ne⟩ := res.1
    change r (s i) = r (s j) at e
    by_cases h : dec (r (s i)) = (o i ^^ f (s i))
    · exact ⟨j,b,fun bad => ne (h.symm.trans ((congrArg dec e).trans bad))⟩
    · exact ⟨i,a,h⟩
  · obtain ⟨i,j,a,b,e,ne⟩ := rf.1
    obtain ⟨x,y⟩ := Prod.mk.inj e
    refine ⟨i,j,a,b,x,?_⟩
    dsimp
    rw [y]
    cases f (s j) <;> simpa using ne

end Predecoder.Channel
