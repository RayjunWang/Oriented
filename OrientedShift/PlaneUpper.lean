import OrientedShift.Walls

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

/-- Look back n steps along one coordinate. -/
def back (a : Axis) (n : ℕ) (x : X) := translate (-(n • basis a)) x

@[simp] theorem back_zero (a : Axis) (x : X) : back a 0 x = x := by simp [back]

theorem back_tr (a b : Axis) (n : ℕ) (x : X) :
    back b n (translate (basis a) x) = translate (basis a) (back b n x) := by
  simp only [back,tr_add,add_comm (basis a)]

theorem back_succ (a : Axis) (n : ℕ) (x : X) :
    back a (n+1) (translate (basis a) x) = back a n x := by
  rw [back,tr_add,back,add_smul,one_smul]
  congr 1
  abel

theorem back_restore (a : Axis) (n : ℕ) (x : X) :
    translate (n • basis a) (back a n x) = x := by
  rw [back,tr_add,add_neg_cancel,tr_zero]

theorem basis_times (a : Axis) (n : ℕ) : δ (n • basis a) 0 ≤ n := by
  apply δ_le.mpr
  intro b
  by_cases h : b = a <;> simp [basis,h]

theorem single {a : Axis} {x : X} {s t : ℕ} (hs : D.Crosses a (back a s x))
    (ht : D.Crosses a (back a t x)) (es : s ≤ 6) (et : t ≤ 6) : s = t := by
  let u := s • basis a - t • basis a
  have he : translate u (back a s x) = back a t x := by
    rw [back,tr_add,back]
    congr 1
    unfold u
    abel
  have h : δ u 0 ≤ 12 := (δ_minus _ _).trans
    ((Nat.add_le_add (basis_times a s) (basis_times a t)).trans (by omega))
  rw [← he] at ht
  have e := D.wide_separated (D.wide_of_cross hs) (D.wide_of_cross ht) h
  simp [u,basis] at e
  omega

def slot (a : Axis) (x : X) : Option (Fin 6) :=
  if h : ∃ i : Fin 6, D.Crosses a (back a i.val x) then some h.choose else none

theorem slot_some {a : Axis} {x : X} {i : Fin 6} :
    D.slot a x = some i ↔ D.Crosses a (back a i.val x) := by
  unfold slot
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    exact fun he => Fin.ext (D.single h.choose_spec he (by omega) (by omega))
  next h => exact ⟨by simp,fun he => (h ⟨i,he⟩).elim⟩

theorem slot_none {a : Axis} {x : X} :
    D.slot a x = none ↔ ∀ i : Fin 6, ¬D.Crosses a (back a i.val x) := by
  constructor
  · intro h i e
    rw [D.slot_some.mpr e] at h
    contradiction
  intro h
  cases e : D.slot a x with
  | none => rfl
  | some i => exact (h i (D.slot_some.mp e)).elim

theorem no_new {a : Axis} {x : X} (h : ¬D.Crosses a (translate (basis a) x))
    (e : D.slot a x = none) : D.slot a (translate (basis a) x) = none := by
  apply D.slot_none.mpr
  rintro ⟨_|n,hn⟩
  · simpa using h
  rw [Fin.val_mk,back_succ]
  exact D.slot_none.mp e ⟨n,by omega⟩

variable [Fintype I] [Nonempty I]

theorem old_symbol {a b : Axis} (hne : a ≠ b) {x : X} {n : ℕ} (hn : n < 6)
    (h : D.Crosses a (back a n x)) :
    D.symbol b (back a 6 (translate (basis a) x)) = D.symbol b (back a 6 x) ∨ n = 5 := by
  by_cases e : n = 5
  · exact Or.inr e
  left
  rw [back_tr]
  symm
  apply D.symbol_constant hne
  intro he
  rw [← back_tr,show 6 = 5+1 by decide,back_succ] at he
  exact e (D.single h he hn.le (by decide))

def data (a b : Axis) (x : X) : Band :=
  ⟨D.symbol a x,D.symbol a (back b 6 x),D.slot a x⟩

theorem pin_pair {a b : Axis} (hne : a ≠ b) {x : X} {n : ℕ} (hn : n ≤ 6)
    (h : D.Crosses a (back a n x)) :
    D.symbol a x = third n ∧ D.symbol a (back b 6 x) = third n := by
  have basic {z : X} (e : D.Wide a (back a n z)) : D.symbol a z = third n := by
    have he := D.symbol_pin e (u := n • basis a)
      ((basis_times a n).trans (by omega)) hn (by simp [basis])
    rw [back_restore] at he
    exact he
  refine ⟨basic (D.wide_of_cross h),basic ?_⟩
  have eq : back a n (back b 6 x) = back b 6 (back a n x) := by
    simp only [back,tr_add,add_comm (-(n • basis a))]
  rw [eq,back]
  apply D.cross_wide h
  · rw [δ_neg]; exact basis_times b 6
  · simp [basis,hne]

theorem pinned {a b : Axis} (hne : a ≠ b) (x : X) : Pinned (D.data a b x) :=
  fun i hi => D.pin_pair hne (x := x) (n := i.val) (by omega) (D.slot_some.mp hi)

theorem transverse_pin {a b : Axis} (hne : a ≠ b) {x : X} {n : ℕ} (hn : n ≤ 6)
    (h : D.Wide a (back b n x)) :
    D.symbol a x = 0 ∧ D.symbol a (back b 6 x) = 0 := by
  constructor
  · have he := D.symbol_pin h (u := n • basis b)
      ((basis_times b n).trans (by omega)) (t := 0) (by decide) (by simp [basis,hne])
    rw [back_restore] at he
    exact he
  · let u := n • basis b - 6 • basis b
    have hu : δ u 0 ≤ 12 := (δ_minus _ _).trans
      ((Nat.add_le_add (basis_times b n) (basis_times b 6)).trans (by omega))
    have he := D.symbol_pin h hu (t := 0) (by simp) (by simp [u,basis,hne])
    have eq : translate u (back b n x) = back b 6 x := by
      rw [back,tr_add,back]
      congr 1
      unfold u
      abel
    rw [eq] at he
    exact he

theorem no_change {a b : Axis} (hne : a ≠ b) (x : X) :
    D.slot b x = D.slot b (translate (basis a) x) ∨
      (D.symbol a (translate (basis a) x) = 0 ∧
        D.symbol a (back b 6 (translate (basis a) x)) = 0) := by
  by_cases he : ∃ n : Fin 6, D.Wide a (back b n.val (translate (basis a) x))
  · obtain ⟨n,hn⟩ := he
    exact Or.inr (D.transverse_pin hne (by omega) hn)
  left
  have e (n : Fin 6) : D.Crosses b (back b n.val (translate (basis a) x)) ↔
      D.Crosses b (back b n.val x) := by
    rw [back_tr]
    exact D.cross_move hne fun h => he ⟨n,by rw [back_tr]; exact h⟩
  cases h : D.slot b x with
  | none =>
    symm
    exact D.slot_none.mpr fun i hi => D.slot_none.mp h i ((e i).mp hi)
  | some i => exact (D.slot_some.mpr ((e i).mpr (D.slot_some.mp h))).symm

theorem enter {a b : Axis} (hne : a ≠ b) {x : X}
    (h : D.Crosses a (translate (basis a) x)) :
    D.symbol b x = D.symbol b (back a 6 (translate (basis a) x)) := by
  let y := translate (basis a) x
  have start : D.Crosses a (back a 0 y) := by rw [back_zero]; exact h
  have eq (m : ℕ) (hm : m < 6) :
      D.symbol b x = D.symbol b (back a (m+1) y) := by
    induction m with
    | zero => rw [show y = translate (basis a) x from rfl,back_succ,back_zero]
    | succ m ih =>
      apply (ih (by omega)).trans
      have he : translate (basis a) (back a (m+1+1) y) = back a (m+1) y := by
        rw [← back_tr,back_succ]
      have hc : ¬D.Crosses a (translate (basis a) (back a (m+1+1) y)) := by
        rw [he]
        intro hc
        have := D.single start hc (by decide) hm.le
        omega
      rw [← he]
      exact (D.symbol_constant hne hc).symm
  exact eq 5 (by decide)

theorem regular {a b : Axis} (hne : a ≠ b) (x : X) :
    RegularStep (D.data a b x) (D.data b a x) (D.data a b (translate (basis a) x))
      (D.data b a (translate (basis a) x)) := by
  let y := translate (basis a) x
  unfold RegularStep data
  dsimp only
  by_cases h : D.Crosses a y
  · have hz : D.Crosses a (back a 0 y) := by rw [back_zero]; exact h
    have none : D.slot a x = none := by
      apply D.slot_none.mpr
      intro i hi
      have he : D.Crosses a (back a (i.val+1) y) := by
        unfold y
        rw [back_succ]
        exact hi
      have := D.single hz he (by decide) (by omega)
      omega
    exact Or.inr (Or.inl ⟨none,D.slot_some.mpr hz,D.enter hne h⟩)
  have eq := D.symbol_constant hne h
  cases hs : D.slot a x with
  | none => exact Or.inl ⟨rfl,D.no_new h hs,eq,D.no_change hne x⟩
  | some i =>
    refine Or.inr (Or.inr ⟨i,rfl,eq,?_⟩)
    have hi := D.slot_some.mp hs
    have he : D.Crosses a (back a (i.val+1) y) := by
      unfold y
      rw [back_succ]
      exact hi
    by_cases small : i.val+1 < 6
    · left
      refine ⟨⟨i.val+1,small⟩,D.slot_some.mpr he,rfl,?_⟩
      exact ((D.old_symbol hne i.isLt hi).resolve_right (by omega)).symm
    right
    have last : i.val+1 = 6 := by omega
    rw [last] at he
    refine ⟨last,D.slot_none.mpr ?_,?_⟩
    · intro j hj
      have := D.single he hj (by decide) (by omega)
      omega
    · exact D.pin_pair hne le_rfl he

theorem step {a b : Axis} (hne : a ≠ b) (x : X) :
    R7 (join (D.data a b x) (D.data b a x))
      (join (D.data a b (translate (basis a) x)) (D.data b a (translate (basis a) x))) := by
  apply join_step (D.symbol_step a x) _ (D.pinned hne.symm x)
    (D.pinned hne _) (D.pinned hne.symm _) (D.regular hne x)
  change W (D.symbol a (back b 6 x)) (D.symbol a (back b 6 (translate (basis a) x)))
  rw [back_tr]
  exact D.symbol_step a _

omit [Nonempty I] in
theorem slot_local (a : Axis) : IsLocallyConstant (D.slot a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have e : ∀ᶠ y in 𝓝 x, ∀ i : Fin 6,
      D.Crosses a (back a i.val y) ↔ D.Crosses a (back a i.val x) :=
    eventually_all.mpr fun i => ((IsLocallyConstant.iff_eventually_eq _).mp
      (lc_shift (D.cross_local a) (-(i.val • basis a))) x).mono fun _ he => Iff.of_eq he
  filter_upwards [e] with y he
  cases h : D.slot a x with
  | none => exact D.slot_none.mpr fun i hi => D.slot_none.mp h i ((he i).mp hi)
  | some i => exact D.slot_some.mpr ((he i).mpr (D.slot_some.mp h))

theorem data_local (a b : Axis) : IsLocallyConstant (D.data a b) :=
  lc_two (lc_two (D.symbol_local a) (lc_shift (D.symbol_local a) (-(6 • basis b))) Prod.mk)
    (D.slot_local a) (fun p t => Band.mk p.1 p.2 t)

include D in
theorem colors : ContinuousTo 2 R7 := by
  let f (x : X) := join (D.data 0 1 x) (D.data 1 0 x)
  have hl : IsLocallyConstant f := lc_two (D.data_local 0 1) (D.data_local 1 0) join
  refine ⟨f,hl.continuous,?_⟩
  rintro x _ ⟨i,rfl⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · exact D.step (show (0 : Axis) ≠ 1 by decide) x
  · have he (z : X) : f z = join (D.data 1 0 z) (D.data 0 1 z) :=
      join_comm (D.pinned (by decide) _) (D.pinned (by decide) _)
    rw [he,he]
    exact D.step (show (1 : Axis) ≠ 0 by decide) x

end Cover
end
end Plane

theorem plane_upper : ContinuousTo 2 R7 := by
  obtain ⟨C,⟨D⟩⟩ := Plane.exists_cover
  let _ := Fintype.ofFinite (Ball 2 10)
  let _ : Nonempty (Ball 2 10) := ⟨⟨0,by simp⟩⟩
  exact D.colors

end OrientedLatticeShift
