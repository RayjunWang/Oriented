import OrientedShift.Grid

set_option autoImplicit false
open Set OrientedLatticeShift.Grid

namespace OrientedLatticeShift
namespace Coding

variable {d r : ℕ}

abbrev Raw (d : ℕ) := Lattice d → Lattice d → Fin 16

def view (g : Lattice d) (w : Raw d) : Raw d := fun s p => w s (p+g)

theorem view_add (g h : Lattice d) (w : Raw d) :
    view g (view h w) = view (g+h) w := by
  funext s p
  simp [view,add_assoc]

@[simp] theorem view_zero (w : Raw d) : view 0 w = w := by
  funext s p
  simp [view]

def Proper (r : ℕ) (w : Raw d) : Prop :=
  ∀ s : Lattice d, s ≠ 0 → δ s 0 ≤ r → ∀ p : Lattice d, w s p ≠ w s (p+s)

theorem Proper.mono {w : Raw d} (hw : Proper r w) {b : ℕ} (hb : b ≤ r) :
    Proper b w := fun _ h e => hw _ h (e.trans hb)

theorem Proper.at_view {w : Raw d} (hw : Proper r w) (g : Lattice d) :
    Proper r (view g w) := by
  intro s hs h p
  simp only [view, add_right_comm p s g]
  exact hw s hs h _

def Same (b : ℕ) (w z : Raw d) : Prop :=
  ∀ s p, δ p 0 ≤ b → w s p = z s p

theorem Same.mono {w z : Raw d} (e : Same r w z) {b : ℕ} (hb : b ≤ r) :
    Same b w z := fun _ _ h => e _ _ (h.trans hb)

theorem Same.at_view {w z : Raw d} {g : Lattice d} {b : ℕ}
    (e : Same r w z) (h : b + δ g 0 ≤ r) : Same b (view g w) (view g z) := by
  intro s p hp
  apply e
  have := δ_plus p g
  omega

def Local {α : Sort*} (f : Raw d → α) : Prop :=
  ∃ b : ℕ, ∀ w z, Same b w z → f w = f z

theorem Local.const {α : Sort*} (a : α) : Local (fun _ : Raw d => a) :=
  ⟨0,fun _ _ _ => rfl⟩

theorem Local.map {α β : Sort*} {f : Raw d → α} (h : Local f) (p : α → β) :
    Local (fun w => p (f w)) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun w z e => congrArg p (hb w z e)⟩

theorem Local.pair {α β γ : Sort*} {f : Raw d → α} {g : Raw d → β}
    (h : Local f) (k : Local g) (p : α → β → γ) :
    Local (fun w => p (f w) (g w)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b, fun w z e => by dsimp only; rw [ha w z (e.mono (by omega)),hb w z (e.mono (by omega))]⟩

theorem Local.at_view {α : Sort*} {f : Raw d → α} (h : Local f) (g : Lattice d) :
    Local (fun w => f (view g w)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a+δ g 0,fun w z e => ha _ _ (e.at_view (le_refl _))⟩

def Sees (r : ℕ) (A : Raw d → Prop) (w : Raw d) : Prop :=
  ∃ g, δ g 0 ≤ r ∧ A (view g w)

theorem Local.sees {A : Raw d → Prop} (h : Local A) (r : ℕ) : Local (Sees r A) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a+r,?_⟩
  intro w z e
  apply propext
  constructor <;> rintro ⟨g,hg,h⟩
  · exact ⟨g,hg,(ha _ _ (e.at_view (g := g) (by omega))) ▸ h⟩
  · exact ⟨g,hg,(ha _ _ (e.at_view (g := g) (by omega))).symm ▸ h⟩

def Separated (r : ℕ) (A : Raw d → Prop) : Prop :=
  ∀ w, Proper r w → A w → ∀ g, δ g 0 ≤ r → A (view g w) → g = 0

def label (r : ℕ) (w : Raw d) (g : Ball d r) : Fin 16 := w g.val 0

theorem label_local (d r : ℕ) : Local (@label d r) :=
  ⟨0,fun w z h => funext fun g => h _ _ (by simp)⟩

theorem label_sep (i : Ball d r → Fin 16) :
    Separated r (fun w => label r w = i) := by
  intro w hw h g hg h'
  by_contra he
  have e := congrFun (Eq.trans h (Eq.symm h')) (⟨g,hg⟩ : Ball d r)
  exact hw g he hg 0 e

/-- A finite greedy construction relative to an arbitrary local predicate. -/
theorem local_net (r : ℕ) {U : Raw d → Prop} (hu : Local U) :
    ∃ A : Raw d → Prop, Local A ∧ (∀ w, A w → U w) ∧ Separated r A ∧
      ∀ w, Proper r w → U w → Sees r A w := by
  classical
  let _ := Fintype.ofFinite (Ball d r)
  suffices ∀ s : Finset (Ball d r → Fin 16),
      ∃ A : Raw d → Prop, Local A ∧ (∀ w, A w → U w) ∧ Separated r A ∧
        ∀ w, Proper r w → U w → label r w ∈ s → Sees r A w by
    obtain ⟨A,ha,hb,hc,he⟩ := this Finset.univ
    exact ⟨A,ha,hb,hc,fun w hw h => he w hw h (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => False, Local.const _, fun _ h => h.elim,fun _ _ h => h.elim,
      fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨A,ha,hb,hc,he⟩ := ih
    let B (w : Raw d) := A w ∨ ((U w ∧ label r w = i) ∧ ¬Sees r A w)
    have hl : Local B :=
      ha.pair ((hu.pair (label_local d r) (fun p a => p ∧ a = i)).pair
        (ha.sees r) (fun p q => p ∧ ¬q)) Or
    refine ⟨B,hl,?_,?_,?_⟩
    · rintro w (h|⟨⟨h,_⟩,_⟩)
      · exact hb w h
      · exact h
    · intro w hw x g hg y
      rcases x with x|⟨⟨_,x⟩,ex⟩ <;> rcases y with y|⟨⟨_,y⟩,ey⟩
      · exact hc _ hw x _ hg y
      · exact (ey ⟨-g,by rw [δ_neg]; exact hg,by rw [view_add,neg_add_cancel,view_zero]; exact x⟩).elim
      · exact (ex ⟨g,hg,y⟩).elim
      · exact label_sep i w hw x g hg y
    · intro w hw h hmem
      by_cases e : Sees r A w
      · obtain ⟨g,hg,hh⟩ := e
        exact ⟨g,hg,Or.inl hh⟩
      · have eq : label r w = i := (Finset.mem_insert.mp hmem).resolve_right
          fun t => e (he w hw h t)
        exact ⟨0,by simp,by rw [view_zero]; exact Or.inr ⟨⟨h,eq⟩,e⟩⟩

/-- A local binary code with a syndetic set of unassigned sites. -/
structure Plan (d : ℕ) where
  guard : ℕ
  reach : ℕ
  bit : Raw d → Fin 2
  hole : Raw d → Prop
  bLocal : Local bit
  hLocal : Local hole
  reserve : ∀ w, Proper guard w → Sees reach hole w

def Plan.blank (d : ℕ) : Plan d where
  guard := 0
  reach := 0
  bit := fun _ => 0
  hole := fun _ => True
  bLocal := Local.const _
  hLocal := Local.const _
  reserve := fun _ _ => ⟨0,by simp,trivial⟩

def Plan.Fits (P : Plan d) (w : Raw d) (x : Config d) : Prop :=
  ∀ g, ¬P.hole (view g w) → x g = P.bit (view g w)

def Breaks (s : Lattice d) (b : ℕ) : Set (Config d) :=
  {x | ∃ g : Lattice d, δ g 0 ≤ b ∧ x g ≠ x (g+s)}

theorem clopen_breaks (s : Lattice d) (b : ℕ) : IsClopen (Breaks s b) := by
  rw [show Breaks s b = ⋃ g : Ball d b, {x : Config d | x g.val ≠ x (g.val+s)} by
    ext; simp [Breaks,Ball]]
  apply isClopen_iUnion_of_finite
  intro g
  exact (isClopen_discrete {a : Fin 2 × Fin 2 | a.1 ≠ a.2}).preimage
    (f := fun x : Config d => (x g.val, x (g.val+s)))
    ((continuous_apply g.val).prodMk (continuous_apply (g.val+s)))

def flip (a : Fin 2) : Fin 2 := a+1

theorem flip_ne : ∀ a : Fin 2, flip a ≠ a := by decide

theorem remote (hd : 0 < d) (n : ℕ) : ∃ t : Lattice d, δ t 0 = n := by
  let t : Lattice d := fun _ => n
  refine ⟨t,le_antisymm (δ_le.mpr (by intro i; simp [t])) ?_⟩
  simpa [t] using δ_le.mp (le_refl (δ t 0)) ⟨0,hd⟩

/-- Choose a sparse set A in the holes. At a site of A, force a difference
from its s-neighbor and protect both sites. Near a distant translate of each
marker at least one old hole survives. -/
theorem protect (hd : 0 < d) (P : Plan d) {s : Lattice d} (hs : s ≠ 0) :
    ∃ (Q : Plan d) (b : ℕ), ∀ w x, Proper Q.guard w → Q.Fits w x →
      Proper P.guard w ∧ P.Fits w x ∧ x ∈ Breaks s b := by
  classical
  obtain ⟨t,ht⟩ := remote hd (P.reach + δ s 0 + 1)
  let r := P.reach + δ t 0 + δ s 0
  let b := r + P.reach
  have rs : δ s 0 ≤ r := by unfold r; omega
  obtain ⟨A,ha,hu,hsep,hc⟩ := local_net r P.hLocal
  let U (w : Raw d) := P.hole w ∧ ¬A w ∧ ¬A (view (-s) w)
  let f (w : Raw d) := if A w then flip (P.bit (view s w)) else P.bit w
  have hf : Local f := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := P.bLocal
    refine ⟨i+j+δ s 0,?_⟩
    intro w z he
    unfold f
    simp only [hi w z (he.mono (by omega)),hj w z (he.mono (by omega)),
      hj (view s w) (view s z) (he.at_view (by omega))]
  have hl : Local U := P.hLocal.pair (ha.pair (ha.at_view (-s))
    (fun p q => ¬p ∧ ¬q)) And
  have hits (w : Raw d) (hw : Proper (P.guard+r) w) : Sees b A w := by
    obtain ⟨g,hg,h⟩ := P.reserve w (hw.mono (by omega))
    obtain ⟨v,hv,h'⟩ := hc _ ((hw.mono (show r ≤ P.guard+r by omega)).at_view g) h
    rw [view_add] at h'
    exact ⟨v+g,(δ_plus _ _).trans (Nat.add_le_add hv hg),h'⟩
  have kept (w : Raw d) (hw : Proper (P.guard+r) w) : Sees (b+r) U w := by
    obtain ⟨g,hg,h⟩ := hits w hw
    let z := view g w
    have hz : Proper (P.guard+r) z := hw.at_view _
    obtain ⟨v,hv,h'⟩ := P.reserve (view t z) ((hz.mono (by omega)).at_view _)
    rw [view_add] at h'
    have low : δ s 0 < δ (v+t) 0 := by
      have hh := δ_triangle t (v+t) 0
      rw [show δ t (v+t) = δ v 0 by rw [δ_comm]; simpa using δ_add v 0 t] at hh
      omega
    have high : δ (v+t) 0 + δ s 0 ≤ r := by
      have := δ_plus v t
      unfold r
      omega
    refine ⟨(v+t)+g,by have := δ_plus (v+t) g; omega,?_⟩
    rw [← view_add]
    refine ⟨h',?_,?_⟩
    · intro he
      have e := hsep z (hz.mono (by omega)) h _ (show δ (v+t) 0 ≤ r by omega) he
      rw [e,δ_self] at low
      omega
    · intro he
      rw [view_add] at he
      have le : δ (-s+(v+t)) 0 ≤ r := by
        have ht' := δ_plus (-s) (v+t)
        rw [δ_neg] at ht'
        omega
      have e := hsep z (hz.mono (by omega)) h _ le he
      have e' : v+t = s := by symm; rw [← neg_add_eq_zero]; exact e
      rw [e'] at low
      exact lt_irrefl _ low
  let Q : Plan d := ⟨P.guard+r,b+r,f,U,hf,hl,kept⟩
  refine ⟨Q,b,?_⟩
  intro w x hw hx
  change Proper (P.guard+r) w at hw
  change ∀ g, ¬U (view g w) → x g = f (view g w) at hx
  refine ⟨hw.mono (by omega),?_,?_⟩
  · intro g hg
    rw [hx g (fun h => hg h.1)]
    exact if_neg (fun e => hg (hu _ e))
  · obtain ⟨g,hg,h⟩ := hits w hw
    have hsg : ¬A (view (g+s) w) := by
      intro he
      rw [add_comm,← view_add] at he
      exact hs (hsep _ ((hw.mono (by omega)).at_view _) h _ rs he)
    have hn : ¬ U (view (g+s) w) := by
      intro e
      apply e.2.2
      rw [view_add,show -s+(g+s) = g by abel]
      exact h
    refine ⟨g,hg,?_⟩
    rw [hx g (fun e => e.2.1 h),hx (g+s) hn]
    unfold f
    rw [if_pos h,if_neg hsg,view_add,add_comm s g]
    exact flip_ne _

def Reachable (V : Set (Config d)) : Prop :=
  IsClosed V ∧ ∃ P : Plan d, ∀ w x, Proper P.guard w → P.Fits w x → x ∈ V

theorem refine_code (hd : 0 < d) (V : {A : Set (Config d) // Reachable A})
    (s : Lattice d) : ∃ W : {A : Set (Config d) // Reachable A},
      W.val ⊆ V.val ∧ ∀ x ∈ W.val, shift s x = x → s = 0 := by
  by_cases h : s = 0
  · exact ⟨V,Subset.rfl,fun _ _ _ => h⟩
  obtain ⟨hv,P,hp⟩ := V.property
  obtain ⟨Q,b,hq⟩ := protect hd P h
  have he : Reachable (V.val ∩ Breaks s b) := by
    refine ⟨hv.inter (clopen_breaks _ _).1,Q,?_⟩
    intro w x hw hx
    obtain ⟨hw',hx',hb⟩ := hq w x hw hx
    exact ⟨hp w x hw' hx',hb⟩
  refine ⟨⟨_,he⟩, inter_subset_left,?_⟩
  rintro x ⟨_,g,_,hg⟩ e
  exact (hg (congrFun e g).symm).elim

theorem exhaustion (hd : 0 < d) :
    ∃ V : ℕ → Set (Config d), (∀ n, Reachable (V n)) ∧ Antitone V ∧
      ∀ x ∈ ⋂ n, V n, Free x := by
  classical
  obtain ⟨s,hs⟩ := exists_surjective_nat (Lattice d)
  choose next hnext using refine_code hd
  have hstart : Reachable (univ : Set (Config d)) :=
    ⟨isClosed_univ,Plan.blank d,fun _ _ _ _ => mem_univ _⟩
  let F : ℕ → {A : Set (Config d) // Reachable A} :=
    Nat.rec ⟨univ,hstart⟩ fun n A => next A (s n)
  refine ⟨fun n => (F n).val,fun n => (F n).property,
    antitone_nat_of_succ_le (fun n => (hnext (F n) (s n)).1),?_⟩
  intro x hx g e
  obtain ⟨n,rfl⟩ := hs g
  exact (hnext (F n) (s n)).2 x (mem_iInter.mp hx (n+1)) e

end Coding
end OrientedLatticeShift
