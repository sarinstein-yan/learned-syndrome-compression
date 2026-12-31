module

public import Predecoder.Safety

@[expose] public section

/-! A spanning tree is encoded by the visited set of a walk. Adding one
leaf inserts a two-step excursion. We count distinct locations, not visits. -/
open scoped symmDiff
namespace Predecoder
namespace Animal
variable {E : Type*} [DecidableEq E] {N : E → Finset E}
    {x y z : E} {A F : Finset E} {n t D : ℕ}

/-- Candidate sets visited by an n-step walk starting at x. -/
def traces (N : E → Finset E) : ℕ → E → Finset (Finset E)
  | 0,x => {{x}}
  | k+1,x => (N x).biUnion fun y => (traces N k y).image (insert x)

theorem prepend (xy : y ∈ N x) (walk : A ∈ traces N n y) :
    insert x A ∈ traces N (n+1) x := by
  rw [traces]
  exact Finset.mem_biUnion.mpr ⟨y,xy,Finset.mem_image.mpr ⟨A,walk,rfl⟩⟩

theorem visit (walk : A ∈ traces N n x) (ya : y ∈ A) (yz : z ∈ N y) (zy : y ∈ N z) :
    insert z A ∈ traces N (n+2) x := by
  induction n generalizing x A with
  | zero =>
    simp only [traces,Finset.mem_singleton] at walk
    subst A
    obtain rfl := Finset.mem_singleton.mp ya
    have base : ({y} : Finset E) ∈ traces N 0 y := by simp [traces]
    simpa [Finset.insert_comm y z] using prepend yz (prepend zy base)
  | succ n ih =>
    rw [traces] at walk
    obtain ⟨v,xv,w⟩ := Finset.mem_biUnion.mp walk
    obtain ⟨B,vb,rfl⟩ := Finset.mem_image.mp w
    rcases Finset.mem_insert.mp ya with rfl|yb
    · have step := prepend yz (prepend zy (prepend xv vb))
      rwa [Finset.insert_comm y z,Finset.insert_idem] at step
    · rw [Finset.insert_comm]
      exact prepend xv (ih vb yb)

theorem count (deg : ∀ x, (N x).card ≤ D) (n : ℕ) (x : E) :
    (traces N n x).card ≤ D^n := by
  induction n generalizing x with
  | zero => simp [traces]
  | succ n ih =>
    rw [traces,pow_succ']
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _y ∈ N x, D^n := Finset.sum_le_sum fun y _ => Finset.card_image_le.trans (ih y)
      _ = (N x).card * D^n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (deg x)

/-- A cut with no crossing neighbor would contradict the growth hypothesis. -/
theorem grow (start : x ∈ F) (large : t < F.card)
    (next : ∀ U ⊂ F, U.Nonempty → ∃ i ∈ U, ∃ j ∈ F \ U, j ∈ N i ∧ i ∈ N j) :
    ∃ A ∈ traces N (2*t) x, A ⊆ F ∧ A.card = t+1 := by
  induction t with
  | zero =>
    exact ⟨{x},by simp [traces],Finset.singleton_subset_iff.mpr start,by simp⟩
  | succ t ih =>
    obtain ⟨A,path,sub,sz⟩ := ih (by omega)
    have ss : A ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by
      rw [eq] at sz
      omega⟩
    obtain ⟨i,ia,j,jf,ij,ji⟩ := next A ss (Finset.card_pos.mp (by omega))
    obtain ⟨jF,ja⟩ := Finset.mem_sdiff.mp jf
    rw [Nat.mul_succ]
    exact ⟨insert j A,visit path ia ij ji,Finset.insert_subset jF sub,
      by rw [Finset.card_insert_of_notMem ja,sz]⟩

variable [Fintype E]

def candidates (N : E → Finset E) (t : ℕ) : Finset (Finset E) :=
  (Finset.univ.biUnion (traces N (2*t))).filter fun A => A.card = t+1

theorem count_candidates (deg : ∀ x, (N x).card ≤ D) (t : ℕ) :
    (candidates N t).card ≤ Fintype.card E * D^(2*t) := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun x _ => count deg (2*t) x)

end Animal

namespace Graph
variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Graph V}
  {h t : ℕ} {A B F : Finset E}

/-- A finite location model can distinguish parallel faults with equal
support and label. Each subset is converted to its actual XOR syndrome. -/
structure Sites (G : Graph V) (E : Type*) where
  supp : E → Finset V
  bit : E → Bool
  edge : ∀ i, G.edge (supp i) (bit i)

namespace Sites
variable (M : G.Sites E)
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def syndrome (F : Finset E) := F.fold (fun x y : Finset V => x ∆ y) ∅ M.supp
def logical (F : Finset E) := F.fold Bool.xor false M.bit

theorem realizes (F : Finset E) : G.Realizes F.card (M.syndrome F) (M.logical F) := by
  induction F using Finset.induction_on with
  | empty => simpa [syndrome,logical] using (Realizes.nil (G := G))
  | @insert i s hi ih =>
    unfold syndrome logical at *
    rw [Finset.card_insert_of_notMem hi,Finset.fold_insert hi,Finset.fold_insert hi]
    exact .step (M.edge i) ih

theorem at_site {x : V} (hx : x ∈ M.syndrome F) : ∃ i ∈ F, x ∈ M.supp i := by
  induction F using Finset.induction_on with
  | empty => simp [syndrome] at hx
  | @insert i s hi ih =>
    unfold syndrome at hx
    rw [Finset.fold_insert hi] at hx
    rcases Finset.mem_symmDiff.mp hx with hx|hx
    · exact ⟨i,Finset.mem_insert_self _ _,hx.1⟩
    · obtain ⟨j,hj,xj⟩ := ih hx.1
      exact ⟨j,Finset.mem_insert_of_mem hj,xj⟩

theorem combine (dis : Disjoint A B) :
    M.syndrome (A ∪ B) = M.syndrome A ∆ M.syndrome B ∧
    M.logical (A ∪ B) = (M.logical A ^^ M.logical B) := by
  have s := Finset.fold_disjUnion (op := (fun x y : Finset V => x ∆ y)) (b₁ := (∅ : Finset V)) (b₂ := ∅)
    (f := M.supp) dis
  have f := Finset.fold_disjUnion (op := Bool.xor) (b₁ := false) (b₂ := false)
    (f := M.bit) dis
  rw [Finset.disjUnion_eq_union,symmDiff_self,Finset.bot_eq_empty] at s
  rw [Finset.disjUnion_eq_union,Bool.xor_self] at f
  exact ⟨s,f⟩

/-- It suffices to cover proximity by an auxiliary graph, which may have
extra neighbors. The exact graph uses all locations within range h. -/
def Covers (h : ℕ) (N : E → Finset E) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Far h (M.supp i) (M.supp j) → j ∈ N i

variable [Fintype E] {M} {N : E → Finset E}

theorem sparse_or_animal (cov : M.Covers h N) (F : Finset E) (t : ℕ) :
    G.Sparse t h (M.syndrome F) (M.logical F) ∨ ∃ A ∈ Animal.candidates N t, A ⊆ F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases small : F.card ≤ t
    · exact .inl (.small (M.realizes F) small)
    by_cases cut : ∃ U ⊂ F, U.Nonempty ∧
        ∀ i ∈ U, ∀ j ∈ F \ U, G.Far h (M.supp i) (M.supp j)
    · obtain ⟨U,ss,ne,sep⟩ := cut
      have su := Finset.ssubset_iff_subset_ne.mp ss |>.1
      have sd := Finset.sdiff_ssubset su ne
      rcases ih U ss with l|⟨A,ca,sub⟩
      · rcases ih _ sd with r|⟨A,ca,sub⟩
        · left
          have far : G.Far h (M.syndrome U) (M.syndrome (F \ U)) := by
            intro x hx y hy
            obtain ⟨i,iu,xi⟩ := M.at_site hx
            obtain ⟨j,jv,yj⟩ := M.at_site hy
            exact sep i iu j jv x xi y yj
          have both := M.combine (Finset.disjoint_sdiff (s := U) (t := F))
          rw [Finset.union_sdiff_of_subset su,Finset.symmDiff_eq_union far.disj] at both
          rw [both.1,both.2]
          exact .join far l r
        · exact .inr ⟨A,ca,sub.trans Finset.sdiff_subset⟩
      · exact .inr ⟨A,ca,sub.trans su⟩
    · right
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
      have next : ∀ U ⊂ F, U.Nonempty → ∃ i ∈ U, ∃ j ∈ F \ U, j ∈ N i ∧ i ∈ N j := by
        intro U ss ne
        by_contra! no
        refine cut ⟨U,ss,ne,?_⟩
        intro i iu j jv
        have neq : i ≠ j := by
          rintro rfl
          exact (Finset.mem_sdiff.mp jv).2 iu
        by_contra bad
        exact no i iu j jv (cov i j neq bad) (cov j i neq.symm (fun f => bad f.swap))
      obtain ⟨A,path,sub,sz⟩ := Animal.grow hx (lt_of_not_ge small) next
      exact ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨x,Finset.mem_univ _,path⟩,sz⟩,sub⟩

end Sites
end Graph
end Predecoder
