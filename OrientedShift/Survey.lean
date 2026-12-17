import OrientedShift.Scale

/-! Reading nearby centers in a clopen marker layer. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Survey
open Leg


open Set Grid Filter
open scoped Topology
open Classical

variable {d R M L : ℕ} {D : Set (FreePart d)} {χ : Lattice d →+ ℤ}

theorem lc_of_finite {A : Type*} [Finite A] {Y : Type*}
    {f : (FreePart d) → A → Y} (h : ∀ i, IsLocallyConstant fun x => f x i) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have e : ∀ᶠ z in 𝓝 x, ∀ i, f z i = f x i :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (h i) x
  exact e.mono fun _ he => funext he

theorem lc_shift {A : Type*} {f : (FreePart d) → A} (hf : IsLocallyConstant f) (g : Lattice d) :
    IsLocallyConstant fun x => f (translate g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact ((tr_cont g).tendsto x).eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp hf (translate g x))

theorem lc_mem {A : Set (FreePart d)} (h : IsClopen A) :
    IsLocallyConstant (fun x : (FreePart d) => x ∈ A) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases e : x ∈ A
  · filter_upwards [h.2.mem_nhds e] with y hy
    exact propext ⟨fun _ => e,fun _ => hy⟩
  · filter_upwards [h.1.isOpen_compl.mem_nhds e] with y hy
    exact propext ⟨fun t => (hy t).elim,fun t => (e t).elim⟩


def scan (D : Set (FreePart d)) (R : ℕ) (x : FreePart d) : Ball d (3*R) → Prop :=
  fun g => translate g.val x ∈ D

theorem lc_scan (o : IsClopen D) (R : ℕ) : IsLocallyConstant (scan D R) :=
  lc_of_finite fun g => lc_shift (lc_mem o) g.val

def center (s : Ball d (3*R) → Prop) : Lattice d :=
  if h : ∃ g, s g then h.choose.val else 0

def height (s : Ball d (3*R) → Prop) : ℕ :=
  if ∃ g, s g then 2*R - δ (center s) 0 else 0

theorem unique (h : Apart (10*R) D) {x : FreePart d} {p : Lattice d}
    (e : translate p x ∈ D) (b : δ p 0 ≤ 3*R) :
    center (scan D R x) = p ∧ height (scan D R x) = 2*R - δ p 0 := by
  have ex : ∃ g, scan D R x g := ⟨⟨p,b⟩,e⟩
  have k : center (scan D R x) = p := by
    rw [center,dif_pos ex]
    apply apart_pair h (show translate ex.choose.val x ∈ D from ex.choose_spec) e
    have a := δ_triangle ex.choose.val 0 p
    rw [δ_comm 0 p] at a
    have := ex.choose.property
    omega
  exact ⟨k,by rw [height,if_pos ex,k]⟩

theorem active {x : FreePart d} (a : 0 < height (scan D R x)) :
    translate (center (scan D R x)) x ∈ D ∧ δ (center (scan D R x)) 0 < 2*R := by
  by_cases ex : ∃ g, scan D R x g
  · rw [height,if_pos ex] at a
    exact ⟨by rw [center,dif_pos ex]; exact ex.choose_spec,by omega⟩
  simp [height,ex] at a

theorem align (r : 5 ≤ R) (h : Apart (10*R) D) {x : FreePart d} {g : Lattice d}
    (b : δ g 0 ≤ 5) (a : 0 < height (scan D R (translate g x))) :
    center (scan D R x) = center (scan D R (translate g x)) + g ∧
      height (scan D R (translate g x)) ≤ height (scan D R x) + 5 := by
  obtain ⟨e,t⟩ := active a
  have u := δ_plus (center (scan D R (translate g x))) g
  rw [tr_add] at e
  obtain ⟨k,l⟩ := unique h e (by omega)
  have v := (unique h (active a).1 (by omega)).2
  exact ⟨k,by omega⟩

theorem motion (r : 5 ≤ R) (h : Apart (10*R) D) (x : FreePart d) {g : Lattice d}
    (b : δ g 0 ≤ 5) :
    height (scan D R (translate g x)) ≤ height (scan D R x) + 5 := by
  by_cases a : 0 < height (scan D R (translate g x))
  · exact (align r h b a).2
  omega

theorem full (r : 5 ≤ R) (h : Apart (10*R) D) {x : FreePart d} (hx : x ∈ near R D) :
    amount R (height (scan D R x)) = 1 := by
  obtain ⟨p,b,e⟩ := near_iff.mp hx
  have hr : 0 < R := by omega
  rw [(unique h e (by omega)).2,← amount_one hr]
  simp only [amount,dif_pos hr,min_eq_right (show R ≤ 2*R - δ p 0 by omega),min_self]

theorem close (r : 5 ≤ R) (h : Apart (10*R) D) (x : FreePart d) {g : Lattice d}
    (b : δ g 0 ≤ 5) :
    dist (amount R (height (scan D R (translate g x)))) (amount R (height (scan D R x))) ≤
      5 / (R : ℝ) := by
  have a := motion r h (translate g x) (g := -g) (by rwa [δ_neg])
  rw [tr_add,neg_add_cancel,tr_zero] at a
  exact amount_dist (by omega) (motion r h _ b) a

structure Atlas (χ : Lattice d →+ ℤ) (M : ℕ) where
  chart : FreePart d → ℤ → Fin 8
  lc : IsLocallyConstant chart
  legal : ∀ x t i, T8 (chart x t) (chart x (t+χ (basis i)))
  common : ∀ x, ∃ u : Room χ M, ∀ g : Lattice d, δ g 0 ≤ 5 →
    ∀ t, chart (translate g x) (t-χ g) ∈ u.opts t

theorem charts [NeZero M] {v : Room χ M} {p : Leg (Room χ M)}
    (c : (Room.clock χ M).Closes v p M) : Nonempty (Atlas χ M) := by
  let := Fintype.ofFinite (Ball d 10)
  obtain ⟨L,l,e,F,H⟩ := mix_layers (Finset.univ : Finset (Ball d 10)) (Room.period χ M) c
  obtain ⟨R,r,k⟩ := small_scale F L
  obtain ⟨U,h,cover⟩ := palette d R (by omega)
  let s (x : FreePart d) (i : Ball d 10) := scan (U i) R x
  let a (x : FreePart d) (i : Ball d 10) := residue L (-χ (center (s x i)))
  let w (x : FreePart d) (i : Ball d 10) := amount R (height (s x i))
  let f (x : FreePart d) := F (a x) (w x)
  refine ⟨fun x => (f x).choose,?_,fun x => (f x).follows,?_⟩
  · have o : IsLocallyConstant s := lc_of_finite (fun i => lc_scan (h i).1 _)
    rw [IsLocallyConstant.iff_eventually_eq] at o ⊢
    intro x
    filter_upwards [o x] with y hy
    unfold f a w
    rw [hy]
  intro x
  obtain ⟨u,hu⟩ := k (w x) (a x) (fun _ => residue_lt l _)
  refine ⟨u,?_⟩
  intro g bg t
  let y := translate g x
  have hw : ∃ i ∈ (Finset.univ : Finset (Ball d 10)), w y i = 1 := by
    obtain ⟨i,hi⟩ := cover y
    exact ⟨i,Finset.mem_univ _,full r (h i).2 hi⟩
  have z : (Room.clock χ M).act (residue L (-χ g)) (f y) = F (a x) (w y) := by
    unfold f
    rw [← H.shift _ _ hw]
    apply H.ignore
    intro i hi
    have pos : 0 < height (s y i) := Nat.pos_of_ne_zero (fun h0 =>
      hi (by unfold w; rw [h0,amount_zero]))
    have u' : center (s x i) = center (s y i) + g := (align r (h i).2 bg pos).1
    unfold a
    rw [residue_add l,u',map_add,neg_add,Nat.mod_eq_of_lt (residue_lt l _)]
  have he : (Room.clock χ M).act (residue L (-χ g)) (f y) ≤ u := by
    rw [z]
    exact hu _ (fun i => close r (h i).2 x bg)
  apply he t
  change (f y).choose (t-χ g) ∈ (f y).opts (t+residue L (-χ g))
  rw [Room.congr_phase _ e l,← sub_eq_add_neg]
  exact Room.allowed _ _

end Survey

end
end Circuit
end OrientedLatticeShift
