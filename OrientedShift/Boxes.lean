import OrientedShift.Interpolation
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
open Set Filter OrientedLatticeShift.Grid
open scoped Topology

namespace OrientedLatticeShift
namespace Plane

abbrev X := FreePart 2
abbrev V := Lattice 2
abbrev Axis := Fin 2

variable {I : Type} [Fintype I] {C : ℕ}

theorem lc_of_finite {A : Type*} [Finite A] {Y : Type*}
    {f : X → A → Y} (h : ∀ i, IsLocallyConstant fun x => f x i) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have e : ∀ᶠ z in 𝓝 x, ∀ i, f z i = f x i :=
    eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (h i) x
  exact e.mono fun _ he => funext he

theorem lc_post {A B : Type*} {f : X → A} (hf : IsLocallyConstant f) (p : A → B) :
    IsLocallyConstant fun x => p (f x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact ((IsLocallyConstant.iff_eventually_eq _).mp hf x).mono fun _ e => congrArg p e

theorem lc_two {A B D : Type*} {f : X → A} {g : X → B}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) (p : A → B → D) :
    IsLocallyConstant fun x => p (f x) (g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hf x,
    (IsLocallyConstant.iff_eventually_eq _).mp hg x] with y h l
  rw [h,l]

theorem lc_shift {A : Type*} {f : X → A} (hf : IsLocallyConstant f) (g : V) :
    IsLocallyConstant fun x => f (translate g x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact ((tr_cont g).tendsto x).eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp hf (translate g x))

theorem lc_mem {A : Set X} (h : IsClopen A) :
    IsLocallyConstant (fun x : X => x ∈ A) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases e : x ∈ A
  · filter_upwards [h.2.mem_nhds e] with y hy
    exact propext ⟨fun _ => e,fun _ => hy⟩
  · filter_upwards [h.1.isOpen_compl.mem_nhds e] with y hy
    exact propext ⟨fun t => (hy t).elim,fun t => (e t).elim⟩

def face (r : ℕ) (b : Bool) : ℤ := if b then r else -(r : ℤ)

def width (C : ℕ) (a : Fin C) : ℕ := 20*C + 1 + a.val

theorem width_bounds (a : Fin C) : 20*C < width C a ∧ width C a ≤ 21*C := by
  unfold width
  omega

abbrev Choice (I : Type) := I × Axis × Bool × Bool × Fin 41

/-- Each previously placed nearby square precludes at most one possible
radius for each choice of axis, two sides and small integer error. -/
theorem avoid (large : Fintype.card (Choice I) < C) (m : I → V) (r : I → ℕ) :
    ∃ a : Fin C, ∀ i j b c, 20 ≤ (face (width C a) b - (m i j + face (r i) c)).natAbs := by
  classical
  by_contra! h
  choose i j b c hh using h
  let gap (a : Fin C) := face (width C a) (b a) - (m (i a) (j a) + face (r (i a)) (c a))
  have he (a : Fin C) : (gap a).natAbs < 20 := hh a
  let ticket (a : Fin C) : Choice I :=
    (i a,j a,b a,c a,⟨(gap a+20).toNat,by have := he a; omega⟩)
  have hi : Function.Injective ticket := by
    intro a l eq
    simp only [ticket, Prod.mk.injEq,Fin.mk.injEq] at eq
    obtain ⟨ei,ej,eb,ec,eg⟩ := eq
    have e : gap a = gap l := by have := he a; have := he l; omega
    unfold gap at e
    rw [ei,ej,eb,ec] at e
    apply Fin.ext
    unfold face width at e
    cases f : b l <;> simp only [f,Bool.false_eq_true,if_false,if_true] at e <;> omega
  have hc := Fintype.card_le_of_injective ticket hi
  rw [Fintype.card_fin] at hc
  exact (Nat.not_le.mpr large) hc

noncomputable section
open Classical

/-- An arbitrary witness, with a fallback where there is none. -/
def pick {A : Type*} (a : A) (P : A → Prop) : A :=
  if h : ∃ t, P t then h.choose else a

theorem pick_spec {A : Type*} (a : A) {P : A → Prop} (h : ∃ t, P t) :
    P (pick a P) := by rw [pick,dif_pos h]; exact h.choose_spec

theorem lc_sample {A : Type*} {f : X → A} {g : X → V}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant fun x => f (translate (g x) x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hg x,
    (IsLocallyConstant.iff_eventually_eq _).mp (lc_shift hf (g x)) x] with y e h
  rw [e,h]

def nextCenter (A : Set X) (r : ℕ) (x : X) : V :=
  (pick (⟨0,by simp⟩ : Ball 2 r) fun g => translate g.val x ∈ A).val

theorem nextCenter_local {A : Set X} (ha : IsClopen A) (r : ℕ) :
    IsLocallyConstant (nextCenter A r) := by
  have e : IsLocallyConstant (fun (x : X) (g : Ball 2 r) => translate g.val x ∈ A) :=
    lc_of_finite fun g => lc_shift (lc_mem ha) _
  exact lc_post e fun p => (pick (⟨0,by simp⟩ : Ball 2 r) p).val

theorem nextCenter_eq {A : Set X} {r : ℕ} (ha : Apart (2*r) A)
    {x : X} {g : V} (hg : δ g 0 ≤ r) (hm : translate g x ∈ A) :
    nextCenter A r x = g := by
  let p : Ball 2 r → Prop := fun v => translate v.val x ∈ A
  let u := pick (⟨0,by simp⟩ : Ball 2 r) p
  have hu : translate u.val x ∈ A := pick_spec _ (P := p) ⟨⟨g,hg⟩,hm⟩
  apply apart_pair ha hu hm
  have h := δ_triangle u.val 0 g
  rw [δ_comm 0 g] at h
  have := u.property
  omega

def ApartFaces (r s : ℕ) (g : V) : Prop :=
  ∀ j b c, 20 ≤ (face r b - (g j + face s c)).natAbs

theorem reverse_faces {r s : ℕ} {g : V} (h : ApartFaces r s (-g)) :
    ApartFaces s r g := by
  intro j b c
  have e := h j c b
  rw [Pi.neg_apply] at e
  omega

def Controlled (C : ℕ) (M : I → Set X) (S : Finset I) (r : I → X → ℕ) : Prop :=
  ∀ i ∈ S, ∀ l ∈ S, i ≠ l → ∀ x ∈ M i, ∀ g, δ g 0 ≤ 100*C →
    translate g x ∈ M l → ApartFaces (r i x) (r l (translate g x)) g

theorem radii (large : Fintype.card (Choice I) < C) (M : I → Set X)
    (hm : ∀ i, IsClopen (M i) ∧ Apart (200*C) (M i)) (S : Finset I) :
    ∃ r : I → X → ℕ, (∀ i, IsLocallyConstant (r i)) ∧
      (∀ i x, 20*C < r i x ∧ r i x ≤ 21*C) ∧ Controlled C M S r := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 20*C+1,fun _ => IsLocallyConstant.const _,fun _ _ => by dsimp only; omega,?_⟩
    simp [Controlled]
  | @insert i S _ ih =>
    obtain ⟨r,hl,hb,hc⟩ := ih
    let m (x : X) (j : I) := nextCenter (M j) (100*C) x
    let v (x : X) (j : I) := r j (translate (m x j) x)
    let q (x : X) := width C (avoid large (m x) (v x)).choose
    have lm : IsLocallyConstant m := lc_of_finite fun j => nextCenter_local (hm j).1 _
    have lv : IsLocallyConstant v := lc_of_finite fun j =>
      lc_sample (hl j) (nextCenter_local (hm j).1 _)
    have lq : IsLocallyConstant q :=
      lc_two lm lv fun a b => width C (avoid large a b).choose
    have fresh (x : X) (j : I) (g : V) (hg : δ g 0 ≤ 100*C)
        (he : translate g x ∈ M j) : ApartFaces (q x) (r j (translate g x)) g := by
      have h : m x j = g :=
        nextCenter_eq (by rw [show 2*(100*C) = 200*C by omega]; exact (hm j).2) hg he
      have e : ApartFaces (q x) (v x j) (m x j) := (avoid large (m x) (v x)).choose_spec j
      unfold v at e
      rw [h] at e
      exact e
    refine ⟨fun j => if j = i then q else r j,?_,?_,?_⟩
    · intro j
      dsimp only
      split
      · exact lq
      · exact hl j
    · intro j x
      dsimp only
      split
      · exact width_bounds _
      · exact hb j x
    intro a ha b hb' hne x hx g hg hy
    dsimp only
    by_cases ai : a = i
    · subst a
      rw [if_pos rfl,if_neg hne.symm]
      exact fresh _ _ _ hg hy
    by_cases bi : b = i
    · subst b
      rw [if_neg ai,if_pos rfl]
      apply reverse_faces
      have e := fresh (translate g x) a (-g) (by rw [δ_neg]; exact hg)
        (by rw [tr_add,neg_add_cancel,tr_zero]; exact hx)
      rw [tr_add,neg_add_cancel,tr_zero] at e
      exact e
    rw [if_neg ai,if_neg bi]
    exact hc a ((Finset.mem_insert.mp ha).resolve_left ai) b
      ((Finset.mem_insert.mp hb').resolve_left bi) hne _ hx _ hg hy

structure Cover (I : Type) (C : ℕ) where
  large : 100 ≤ C
  M : I → Set X
  clopen : ∀ i, IsClopen (M i)
  far : ∀ i, Apart (200*C) (M i)
  all : ∀ x, ∃ i, x ∈ near (20*C) (M i)
  rad : I → X → ℕ
  localR : ∀ i, IsLocallyConstant (rad i)
  bounds : ∀ i x, 20*C < rad i x ∧ rad i x ≤ 21*C
  faces : ∀ i l, i ≠ l → ∀ x ∈ M i, ∀ g, δ g 0 ≤ 100*C →
    translate g x ∈ M l → ApartFaces (rad i x) (rad l (translate g x)) g

theorem exists_cover : ∃ C, Nonempty (Cover (Ball 2 10) C) := by
  let _ := Fintype.ofFinite (Ball 2 10)
  let C := Fintype.card (Choice (Ball 2 10)) + 100
  have hlarge : 100 ≤ C := by unfold C; omega
  obtain ⟨M,h,hall⟩ := palette 2 (20*C) (by omega)
  rw [show 10*(20*C) = 200*C by omega] at h
  obtain ⟨r,hr,hb,hf⟩ := radii (C := C) (by unfold C; omega) M h Finset.univ
  exact ⟨C,⟨⟨hlarge,M,fun i => (h i).1,fun i => (h i).2,hall,r,hr,hb,
    fun i j => hf i (Finset.mem_univ _) j (Finset.mem_univ _)⟩⟩⟩

namespace Cover
omit [Fintype I]
variable (D : Cover I C)

def Center (x : X) (i : I) (g : V) : Prop := translate g x ∈ D.M i
def R (x : X) (i : I) (g : V) : ℕ := D.rad i (translate g x)

theorem size (x : X) (i : I) (g : V) : 20*C < D.R x i g ∧ D.R x i g ≤ 21*C :=
  D.bounds i _

@[simp] theorem center_move (x : X) (i : I) (u g : V) :
    D.Center (translate u x) i g ↔ D.Center x i (g+u) := by
  simp [Center,tr_add]

@[simp] theorem R_move (x : X) (i : I) (u g : V) :
    D.R (translate u x) i g = D.R x i (g+u) := by
  simp [R,tr_add]

def line (x : X) (i : I) (g : V) (a : Axis) (b : Bool) : ℤ :=
  g a + face (D.R x i g) b

theorem line_move (x : X) (i : I) (a : Axis) (b : Bool) (u g : V) :
    D.line (translate u x) i g a b = D.line x i (g+u) a b - u a := by
  simp [line]
  omega

theorem gap {x : X} {i j : I} {g h : V} (hg : D.Center x i g) (hh : D.Center x j h)
    (hd : δ g h ≤ 100*C) (a : Axis) (b c : Bool) :
    D.line x i g a b = D.line x j h a c ∨
    20 ≤ (D.line x i g a b - D.line x j h a c).natAbs := by
  by_cases e : i = j
  · subst j
    have eq := apart_pair (D.far i) hg hh (show δ g h ≤ 200*C by omega)
    subst h
    have hz := D.size x i g
    have hc := D.large
    by_cases hbc : b = c
    · left; rw [hbc]
    right
    unfold line face
    cases b <;> cases c <;> simp at hbc ⊢ <;> omega
  right
  have f := D.faces _ _ e _ hg (h-g) (by rw [δ_sub,δ_comm]; exact hd)
    (by rw [tr_add,sub_add_cancel]; exact hh) a b c
  rw [tr_add,sub_add_cancel, Pi.sub_apply] at f
  unfold line R
  omega

end Cover

end

end Plane
end OrientedLatticeShift
