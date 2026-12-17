import OrientedShift.Boxes

set_option autoImplicit false
open Set Filter OrientedLatticeShift.Grid
open scoped Topology

namespace OrientedLatticeShift
namespace Plane
noncomputable section
open Classical
variable {I : Type} {C : ℕ}

namespace Cover
variable (D : Cover I C)

def Inside (x : X) (i : I) (g : V) (a : Axis) : Prop :=
  D.line x i g a false ≤ 0 ∧ 0 < D.line x i g a true

def Contains (x : X) (i : I) (g : V) : Prop :=
  D.Center x i g ∧ ∀ a, D.Inside x i g a

def Crosses (a : Axis) (x : X) : Prop :=
  ∃ i g, D.Center x i g ∧ (∃ b, D.line x i g a b = 0) ∧
    ∀ j, j ≠ a → D.Inside x i g j

/-- A slightly wider test used close to the ends of a side. -/
def Wide (a : Axis) (x : X) : Prop :=
  ∃ i g b, D.Center x i g ∧ δ g 0 ≤ 22*C ∧ D.line x i g a b = 0

theorem narrow {x : X} {i : I} {g : V} {a : Axis}
    (h : D.Inside x i g a ∨ ∃ b, D.line x i g a b = 0) : (g a - 0).natAbs ≤ 21*C := by
  have he := D.size x i g
  unfold Inside line face at h
  rcases h with h|⟨b,h⟩
  · simp at h
    omega
  · cases b <;> simp at h <;> omega

theorem small {x : X} {i : I} {g : V} (h : D.Contains x i g) :
    δ g 0 ≤ 21*C :=
  δ_le.mpr fun a => D.narrow (Or.inl (h.2 a))

theorem exists_host (x : X) : ∃ i g, D.Contains x i g := by
  obtain ⟨i,hi⟩ := D.all x
  obtain ⟨g,hg,h⟩ := near_iff.mp hi
  refine ⟨i,g,h,?_⟩
  intro a
  have hline := δ_le.mp hg a
  have hr := D.size x i g
  rw [Pi.zero_apply] at hline
  simp [Inside,line,face]
  omega

theorem cross_small {x : X} {a : Axis} {i : I} {g : V}
    (hz : ∃ b, D.line x i g a b = 0) (hh : ∀ j, j ≠ a → D.Inside x i g j) :
    δ g 0 ≤ 21*C := by
  apply δ_le.mpr
  intro j
  by_cases e : j = a
  · subst j; exact D.narrow (Or.inr hz)
  exact D.narrow (Or.inl (hh j e))

theorem cross_wide {a : Axis} {x : X} (h : D.Crosses a x) {u : V}
    (hs : δ u 0 ≤ 6) (ha : u a = 0) : D.Wide a (translate u x) := by
  obtain ⟨i,g,hg,⟨b,hb⟩,hi⟩ := h
  refine ⟨i,g-u,b,?_,?_,?_⟩
  · simpa using hg
  · have h := D.cross_small (a := a) (i := i) (g := g) (x := x) ⟨b,hb⟩ hi
    rw [δ_sub]
    have := δ_triangle g 0 u
    rw [δ_comm 0 u] at this
    have := D.large
    omega
  · rw [line_move,sub_add_cancel,hb,ha,sub_zero]

theorem wide_of_cross {a : Axis} {x : X} (h : D.Crosses a x) : D.Wide a x := by
  simpa using D.cross_wide h (u := 0) (by simp) (by simp)

theorem wide_separated {a : Axis} {x : X} {u : V}
    (hx : D.Wide a x) (hy : D.Wide a (translate u x)) (hs : δ u 0 ≤ 12) : u a = 0 := by
  obtain ⟨i,g,b,hg,h1,hb⟩ := hx
  obtain ⟨j,h,c,hh,h2,hc⟩ := hy
  rw [center_move] at hh
  rw [line_move] at hc
  have hd : δ g (h+u) ≤ 100*C := by
    have he := δ_triangle g 0 (h+u)
    rw [δ_comm 0] at he
    have := δ_plus h u
    have := D.large
    omega
  have el := D.gap hg hh hd a b c
  have := δ_le.mp hs a
  rw [Pi.zero_apply] at this
  omega

theorem inside_parallel {a j : Axis} (hne : j ≠ a) (x : X) (i : I) (g : V) :
    D.Inside (translate (basis a) x) i g j ↔ D.Inside x i (g+basis a) j := by
  simp [Inside,line_move,basis,hne]

theorem at_edge {a : Axis} {x : X} {i : I} {g : V}
    (h : ¬ (D.Inside (translate (basis a) x) i g a ↔ D.Inside x i (g+basis a) a)) :
    ∃ b, D.line (translate (basis a) x) i g a b = 0 := by
  by_contra! hn
  have h0 := hn false
  have h1 := hn true
  simp only [Inside,line_move,show basis a a = 1 by simp [basis]] at h h0 h1
  exact h (by omega)

theorem contains_move {a : Axis} {x : X} (h : ¬D.Crosses a (translate (basis a) x))
    (i : I) (g : V) :
    D.Contains (translate (basis a) x) i g ↔ D.Contains x i (g+basis a) := by
  unfold Contains
  rw [center_move]
  apply and_congr_right
  intro hm
  have aux (hp : ∀ j, j ≠ a → D.Inside (translate (basis a) x) i g j) :
      D.Inside (translate (basis a) x) i g a ↔ D.Inside x i (g+basis a) a := by
    by_contra e
    exact h ⟨i,g,(D.center_move _ _ _ _).mpr hm,D.at_edge e,hp⟩
  constructor
  · intro hu j
    by_cases he : j = a
    · subst j; exact (aux fun l _ => hu l).mp (hu a)
    exact (D.inside_parallel he _ _ _).mp (hu j)
  · intro hu j
    by_cases he : j = a
    · subst j; exact (aux fun l hn => (D.inside_parallel hn _ _ _).mpr (hu l)).mpr (hu a)
    exact (D.inside_parallel he _ _ _).mpr (hu j)

theorem basis_small (a : Axis) : δ (basis a) 0 ≤ 1 := by
  apply δ_le.mpr
  intro b
  by_cases h : b = a <;> simp [basis,h]

theorem δ_minus (g h : V) : δ (g-h) 0 ≤ δ g 0 + δ h 0 := by
  rw [δ_sub,δ_comm h 0]
  exact δ_triangle _ _ _

theorem cross_move {a b : Axis} (hne : a ≠ b) {x : X}
    (h : ¬ D.Wide a (translate (basis a) x)) :
    D.Crosses b (translate (basis a) x) ↔ D.Crosses b x := by
  have eq (i : I) (g : V) (hg : D.Center (translate (basis a) x) i g)
      (hd : δ g 0 ≤ 22*C) (j : Axis) :
      D.Inside (translate (basis a) x) i g j ↔ D.Inside x i (g+basis a) j := by
    by_cases hj : j = a
    · subst j
      by_contra e
      obtain ⟨c,hc⟩ := D.at_edge e
      exact h ⟨i,g,c,hg,hd,hc⟩
    exact D.inside_parallel hj _ _ _
  constructor
  · rintro ⟨i,g,hg,⟨c,hc⟩,hh⟩
    have hd := D.cross_small (x := translate (basis a) x) (a := b) (i := i)
      (g := g) ⟨c,hc⟩ hh
    rw [line_move,show basis a b = 0 by simp [basis,hne.symm],sub_zero] at hc
    exact ⟨i,g+basis a,(D.center_move _ _ _ _).mp hg,⟨c,hc⟩,
      fun j hj => (eq i g hg (by omega) j).mp (hh j hj)⟩
  · rintro ⟨i,g,hg,⟨c,hc⟩,hh⟩
    have hd := D.cross_small (x := x) (a := b) (i := i) (g := g) ⟨c,hc⟩ hh
    have ht : δ (g-basis a) 0 ≤ 22*C := by
      have := δ_minus g (basis a)
      have := basis_small a
      have := D.large
      omega
    have hm : D.Center (translate (basis a) x) i (g-basis a) := by simpa using hg
    refine ⟨i,g-basis a,hm,⟨c,?_⟩,?_⟩
    · rw [line_move,sub_add_cancel,hc,show basis a b = 0 by simp [basis,hne.symm],sub_zero]
    intro j hj
    apply (eq _ _ hm ht j).mpr
    rw [sub_add_cancel]
    exact hh j hj

variable [Fintype I]

theorem locally_fixed (x : X) (N : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ i g, δ g 0 ≤ N →
      (D.Center y i g ↔ D.Center x i g) ∧ D.R y i g = D.R x i g := by
  have all : ∀ᶠ y in 𝓝 x, ∀ i, ∀ g : Ball 2 N,
      (D.Center y i g.val ↔ D.Center x i g.val) ∧ D.R y i g.val = D.R x i g.val := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_shift (lc_mem (D.clopen i)) g.val) x,
      (IsLocallyConstant.iff_eventually_eq _).mp (lc_shift (D.localR i) g.val) x] with y e r
    exact ⟨Iff.of_eq e,r⟩
  exact all.mono fun _ h i g hg => h i ⟨g,hg⟩

theorem cross_local (a : Axis) : IsLocallyConstant (D.Crosses a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [D.locally_fixed x (21*C)] with y hy
  apply propext
  constructor
  · rintro ⟨i,g,hg,hz,h⟩
    obtain ⟨e,f⟩ := hy i g (D.cross_small hz h)
    exact ⟨i,g,e.mp hg,by simpa only [line,← f] using hz,by simpa only [Inside,line,← f] using h⟩
  · rintro ⟨i,g,hg,hz,h⟩
    obtain ⟨e,f⟩ := hy i g (D.cross_small hz h)
    exact ⟨i,g,e.mpr hg,by simpa only [line,f] using hz,by simpa only [Inside,line,f] using h⟩

def Present (x : X) (i : I) : Prop := ∃ g, D.Contains x i g

theorem present_local : IsLocallyConstant D.Present := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [D.locally_fixed x (21*C)] with y hy
  funext i
  apply propext
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨e,f⟩ := hy i g (D.small h)
    exact ⟨g,e.mp h.1,by simpa only [Inside,line,← f] using h.2⟩
  · rintro ⟨g,h⟩
    obtain ⟨e,f⟩ := hy i g (D.small h)
    exact ⟨g,e.mpr h.1,by simpa only [Inside,line,f] using h.2⟩

section
variable [Nonempty I]

def index (x : X) := pick (Classical.arbitrary I) (D.Present x)

omit [Fintype I] in
theorem has_index (x : X) : D.Present x (D.index x) :=
  pick_spec _ (D.exists_host x)

def owner (x : X) : V := nextCenter (D.M (D.index x)) (100*C) x

omit [Fintype I] in
theorem owner_eq {x : X} {g : V} (h : D.Contains x (D.index x) g) : D.owner x = g :=
  nextCenter_eq (by rw [show 2*(100*C) = 200*C by omega];exact D.far _)
    (show δ g 0 ≤ 100*C by have := D.small h; omega) h.1

omit [Fintype I] in
theorem owner_small (x : X) : δ (D.owner x) 0 ≤ 21*C := by
  obtain ⟨g,h⟩ := D.has_index x
  rw [D.owner_eq h]
  exact D.small h

omit [Fintype I] in
theorem owner_move {a : Axis} {x : X} (h : ¬ D.Crosses a (translate (basis a) x)) :
    D.owner (translate (basis a) x) = D.owner x - basis a := by
  have hp : D.Present (translate (basis a) x) = D.Present x := by
    funext i
    apply propext
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨_,(D.contains_move h i g).mp hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨g-basis a,(D.contains_move h i _).mpr (by rw [sub_add_cancel]; exact hg)⟩
  have hi : D.index (translate (basis a) x) = D.index x := by unfold index; rw [hp]
  obtain ⟨g,hg⟩ := D.has_index x
  rw [D.owner_eq hg]
  apply D.owner_eq
  rw [hi,D.contains_move h,sub_add_cancel]
  exact hg

theorem owner_local : IsLocallyConstant D.owner := by
  have hi : IsLocallyConstant D.index := lc_post D.present_local (pick (Classical.arbitrary I))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hi x,
    (IsLocallyConstant.iff_eventually_eq _).mp (nextCenter_local
      (D.clopen (D.index x)) (100*C)) x] with y e f
  unfold owner
  rw [e,f]

end

def Anchors (a : Axis) (x : X) : Set ℤ :=
  {z | ∃ i g b, D.Center x i g ∧ δ g 0 ≤ 45*C ∧ D.line x i g a b = z}

theorem anchors_finite (a : Axis) (x : X) : (D.Anchors a x).Finite := by
  let f (e : I × Ball 2 (45*C) × Bool) := D.line x e.1 e.2.1.val a e.2.2
  apply (Set.finite_range f).subset
  rintro z ⟨i,g,b,_,hg,hz⟩
  exact ⟨(i,⟨g,hg⟩,b),hz⟩

def cuts (a : Axis) (x : X) := (D.anchors_finite a x).toFinset

theorem mem_cuts {a : Axis} {x : X} {z : ℤ} :
    z ∈ D.cuts a x ↔ z ∈ D.Anchors a x := Set.Finite.mem_toFinset _

theorem cuts_spaced (a : Axis) (x : X) : Spaced (D.cuts a x) := by
  intro l hl r hr e
  obtain ⟨i,g,b,hg,h1,rfl⟩ := D.mem_cuts.mp hl
  obtain ⟨j,h,c,hh,h2,rfl⟩ := D.mem_cuts.mp hr
  have hs : δ g h ≤ 100*C := by
    have he := δ_triangle g 0 h
    rw [δ_comm 0 h] at he
    omega
  have := D.gap hg hh hs a b c
  omega

theorem cuts_local (a : Axis) : IsLocallyConstant (D.cuts a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [D.locally_fixed x (45*C)] with y hy
  ext z
  rw [mem_cuts,mem_cuts]
  constructor
  · rintro ⟨i,g,b,hg,hs,hz⟩
    obtain ⟨e,f⟩ := hy i g hs
    exact ⟨i,g,b,e.mp hg,hs,by simpa only [line,← f] using hz⟩
  · rintro ⟨i,g,b,hg,hs,hz⟩
    obtain ⟨e,f⟩ := hy i g hs
    exact ⟨i,g,b,e.mpr hg,hs,by simpa only [line,f] using hz⟩

def chart (a : Axis) (x : X) := (words _ (D.cuts_spaced a x)).choose

theorem chart_valid (a : Axis) (x : X) : Word (D.cuts a x) (D.chart a x) :=
  (words _ (D.cuts_spaced a x)).choose_spec

theorem chart_local (a : Axis) : IsLocallyConstant (D.chart a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (D.cuts_local a) x] with y e
  unfold chart
  congr 1
  exact congrArg Word e

variable [Nonempty I]

/-- The word of an owner is read in coordinates centered at that owner. -/
def symbol (a : Axis) (x : X) : Fin 6 :=
  D.chart a (translate (D.owner x) x) (-(D.owner x a))

theorem symbol_local (a : Axis) : IsLocallyConstant (D.symbol a) :=
  lc_two (lc_sample (D.chart_local a) D.owner_local) D.owner_local fun w g => w (-(g a))

omit [Nonempty I] in
theorem chart_pin {a : Axis} {x : X} (hw : D.Wide a x) {u : V} (hu : δ u 0 ≤ 22*C)
    {t : ℕ} (ht : t ≤ 6) : D.chart a (translate u x) (-(u a)+t) = third t := by
  obtain ⟨i,g,b,hg,hs,hb⟩ := hw
  apply (D.chart_valid a _).2 _ _ t ht
  apply D.mem_cuts.mpr
  refine ⟨i,g-u,b,by simpa using hg,?_,?_⟩
  · have := δ_minus g u
    omega
  · rw [line_move,sub_add_cancel,hb,zero_sub]

theorem symbol_pin {a : Axis} {x : X} (hw : D.Wide a x)
    {u : V} (hu : δ u 0 ≤ 12) {t : ℕ} (ht : t ≤ 6) (he : u a = t) :
    D.symbol a (translate u x) = third t := by
  let g := D.owner (translate u x)
  have hs : δ (g+u) 0 ≤ 22*C := by
    have hg : δ g 0 ≤ 21*C := D.owner_small _
    have := δ_plus g u
    have := D.large
    omega
  unfold symbol
  rw [tr_add,show -(D.owner (translate u x) a) = -((g+u) a) + t by
    rw [Pi.add_apply,he]; unfold g; omega]
  exact D.chart_pin hw (by omega) ht

theorem symbol_step (a : Axis) (x : X) :
    W (D.symbol a x) (D.symbol a (translate (basis a) x)) := by
  let g := D.owner x
  have e := (D.chart_valid a (translate g x)).1 (-(g a))
  by_cases h : D.Crosses a (translate (basis a) x)
  · have hw := D.wide_of_cross h
    have z : D.symbol a (translate (basis a) x) = 0 := by
      simpa [third] using D.symbol_pin hw (u := 0) (by simp) (t := 0) (by decide) (by simp)
    have hs : δ (g-basis a) 0 ≤ 22*C := by
      have hg : δ g 0 ≤ 21*C := D.owner_small _
      have := δ_minus g (basis a)
      have := basis_small a
      have := D.large
      omega
    have w := D.chart_pin hw (u := g-basis a) (by omega) (t := 0) (by decide)
    rw [tr_add,sub_add_cancel,Pi.sub_apply,show basis a a = 1 by simp [basis],
      show -(g a-1)+(↑(0 : ℕ) : ℤ) = -(g a)+1 by omega] at w
    rw [z]
    rw [w] at e
    exact e
  · unfold symbol
    rw [D.owner_move h,tr_add,sub_add_cancel,Pi.sub_apply,show basis a a = 1 by simp [basis],
      show -(D.owner x a-1) = -D.owner x a+1 by omega]
    exact e

theorem symbol_constant {a b : Axis} (hne : a ≠ b) {x : X}
    (h : ¬D.Crosses a (translate (basis a) x)) :
    D.symbol b x = D.symbol b (translate (basis a) x) := by
  unfold symbol
  rw [D.owner_move h,tr_add,sub_add_cancel,Pi.sub_apply,
    show basis a b = 0 by simp [basis,hne.symm],sub_zero]

end Cover
end

end Plane
end OrientedLatticeShift
