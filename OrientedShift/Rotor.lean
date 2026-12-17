import OrientedShift.Recenter
import Mathlib.Data.Nat.ModEq

/-! Actions on fans with one block and with m repeated blocks. A full
turn of the small fan moves the large fan by precisely one block. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Rotor
open Leg


variable {X : Type} [TopologicalSpace X] {m N : ℕ} {A : Wheel X} {x : X}

def turn (m n : ℕ) (i : Fin N) : Fin N :=
  ⟨(i.val + n*(m-1)) % N,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp] theorem turn_zero (m : ℕ) (i : Fin N) : turn m 0 i = i := by
  apply Fin.ext
  simp [turn,Nat.mod_eq_of_lt i.isLt]

theorem turn_add (m a b : ℕ) (i : Fin N) : turn m (a+b) i = turn m b (turn m a i) := by
  apply Fin.ext
  simp only [turn,Nat.add_mul,Nat.mod_add_mod,Nat.add_assoc]

theorem turn_all (m : ℕ) (i : Fin N) : turn m N i = i := by
  apply Fin.ext
  simp [turn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]

variable [NeZero m]

def lane (i : Fin (m*m)) : Fin m := ⟨i.val % m,Nat.mod_lt _ (NeZero.pos _)⟩
def row (i : Fin (m*m)) := i.val / m

theorem row_lt (i : Fin (m*m)) : row i < m := (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr i.isLt

theorem lane_turn (n : ℕ) (i : Fin (m*m)) :
    lane (turn m n i) = turn m n (lane i) := by
  apply Fin.ext
  simp only [lane,turn,Nat.mod_mod_of_dvd _ (dvd_mul_right m m),Nat.mod_add_mod]

omit [NeZero m] in
theorem full_turn (n : ℕ) (i : Fin m) : turn m (n*m) i = i := by
  apply Fin.ext
  change (i.val+n*m*(m-1))%m = i.val
  rw [Nat.mul_comm n m,Nat.mul_assoc]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]

theorem lane_back (n : ℕ) (i : Fin (m*m)) : lane (turn m (n*m) i) = lane i := by
  rw [lane_turn,full_turn]

theorem row_turn {n : ℕ} (hn : n < m) (i : Fin (m*m)) :
    row (turn m (n*m) i) = 0 ↔ row i = n := by
  have hm := NeZero.pos m
  have e : (n + n*(m-1)) % m = 0 := by
    rw [Nat.add_comm n (n*(m-1)),← Nat.mul_succ,Nat.succ_eq_add_one, Nat.sub_add_cancel hm, Nat.mul_mod_left]
  change (i.val + n*m*(m-1)) % (m*m) / m = 0 ↔ _
  rw [Nat.mod_mul_right_div_self,Nat.mul_comm n m,Nat.mul_assoc,Nat.add_mul_div_left _ _ hm]
  change (row i + n*(m-1)) % m = 0 ↔ _
  refine ⟨fun h => ?_,fun h => by rw [h,e]⟩
  have z : row i ≡ n [MOD m] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n*(m-1)))
    (show row i + n*(m-1) ≡ n + n*(m-1) [MOD m] from h.trans e.symm)
  exact (Nat.mod_eq_of_lt (row_lt i)).symm.trans (Eq.trans z (Nat.mod_eq_of_lt hn))

def anchors (A : Wheel X) (m : ℕ) (x : X) (i : Fin m) := A.act i x

theorem anchor_turn (h : A.Period m) (n : ℕ) (i : Fin m) :
    A.act n (anchors A m x (turn m n i)) = anchors A m x i := by
  change A.act n (A.act ((i.val+n*(m-1))%m) x) = A.act i.val x
  rw [h.mod,← A.at_add,show n+(i.val+n*(m-1)) = i.val+n*m by
    rw [Nat.add_left_comm,Nat.add_comm n (n*(m-1)),← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (NeZero.pos m)],(h.mul n).skip]

section
omit [NeZero m]

def Good (A : Wheel X) (m : ℕ) (f : Fin N → X) : Prop :=
  ∀ n i, A.act n (f (turn m n i)) = f i

variable {f : Fin N → X}

def action (h : Good A m f) (n : ℕ) : C(Fan f,Fan f) :=
  ⟨fun u => ⟨A.act n u.tip,fun i => ((u.arm (turn m n i)).map (A.act n).continuous).cast
    (h n i).symm rfl⟩,by
    apply Fan.cont
    · change Continuous fun u : Fan f => A.act n u.tip
      exact (A.act n).continuous.comp Fan.cont_tip
    intro i
    exact (A.act n).continuous.comp (Fan.cont_arm (turn m n i))⟩

@[simp] theorem act_tip (h : Good A m f) (n : ℕ) (u : Fan f) :
    (action h n u).tip = A.act n u.tip := rfl
@[simp] theorem act_arm (h : Good A m f) (n : ℕ) (u : Fan f) (i : Fin N) (t : I) :
    (action h n u).arm i t = A.act n (u.arm (turn m n i) t) := rfl

def wheel (h : Good A m f) : Wheel (Fan f) where
  act := action h
  zero := by
    apply ContinuousMap.ext
    intro u
    apply Fan.ext
    · simp
    intro i t
    change (action h 0 u).arm i t = u.arm i t
    rw [act_arm,turn_zero,A.apply_zero]
  add a b := by
    apply ContinuousMap.ext
    intro u
    apply Fan.ext
    · simp only [act_tip,ContinuousMap.comp_apply,A.at_add]
    intro i t
    change (action h (a+b) u).arm i t = (action h a (action h b u)).arm i t
    rw [act_arm,act_arm,act_arm,A.at_add,turn_add]

theorem wheel_period (h : Good A m f) (a : A.Period N) : (wheel h).Period N := by
  apply ContinuousMap.ext
  intro u
  change action h N u = u
  apply Fan.ext
  · rw [act_tip,a.back]
  intro i t
  rw [act_arm,turn_all,a.back]

end

def small (h : A.Period m) (x : X) : Wheel (Fan (anchors A m x)) :=
  wheel (m := m) (A := A) (fun n i => anchor_turn h n i)

def large (h : A.Period m) (x : X) : Wheel (Fan (anchors A m x ∘ lane)) :=
  wheel (m := m) (A := A) (fun n i => by
    dsimp only [Function.comp_def]
    rw [lane_turn,anchor_turn h])

theorem small_period (h : A.Period m) (x : X) : (small h x).Period m :=
  wheel_period _ h

theorem large_period (h : A.Period m) (x : X) : (large h x).Period (m*m) :=
  wheel_period _ (h.mul m)

theorem projects (h : A.Period m) (x : X) :
    Wheel.Equivariant (large h x) A (Fan.point _) := fun _ _ => rfl

theorem repeats (h : A.Period m) (x : X) :
    Wheel.Equivariant (small h x) (large h x) (Fan.repeatArms _ lane) := by
  intro n u
  apply Fan.ext
  · rfl
  intro i t
  change A.act n (u.arm (turn m n (lane i)) t) = A.act n (u.arm (lane (turn m n i)) t)
  rw [lane_turn]

theorem repeated_fixed (h : A.Period m) (x : X) (u : Fan (anchors A m x)) :
    (large h x).act m (Fan.repeatArms _ lane u) = Fan.repeatArms _ lane u := by
  rw [← repeats h x m,(small_period h x).back]

theorem repeated_move (h : A.Period m) (x : X) (p : Leg (Fan (anchors A m x))) :
    (large h x).move m (push (Fan.repeatArms _ lane) p) = push (Fan.repeatArms _ lane) p := by
  rw [← (repeats h x).move,(small_period h x).move]

omit [NeZero m] in
theorem reduced {p : Leg X} (c : A.Closes x p m) (h : A.Period m) (i : ℕ) :
    A.walk p (i%m) = A.walk p i := by
  have t := (c.times h (i/m)).skip (h.mul (i/m)) (i%m)
  rw [Nat.mul_comm (i/m) m,Nat.mod_add_div] at t
  exact t.symm

theorem smaller_step {p : Leg X} (c : A.Closes x p m) (h : A.Period m) :
    ∃ u q, (small h x).Step u q := by
  have pick (i : Fin m) : ∃ a : Path (anchors A m x i) x, seg a = (A.walk p i)⁻¹ :=
    representative _ (c.walk_dst i) (c.walk_src i)
  let u : Fan (anchors A m x) := ⟨x,fun i => (pick i).choose⟩
  let v := (small h x).act 1 u
  obtain ⟨g,hg⟩ : ∃ g : Path u.tip v.tip, seg g = p := representative _ c.src c.dst
  have s (i : Fin m) : seg (u.arm i) = (A.walk p i)⁻¹ := (pick i).choose_spec
  have k (i : Fin m) : seg (v.arm i) = A.move 1 (seg (u.arm (turn m 1 i))) := by
    unfold v small wheel action
    simp only [ContinuousMap.coe_mk,seg_cast,seg_map,Wheel.move]
  have eq (i : Fin m) : seg (u.arm i) * seg g = seg (v.arm i) := by
    rw [s,hg,k,s,Wheel.move_inv]
    have j : A.walk p (turn m 1 i) = A.walk p (i.val+(m-1)) := by
      change A.walk p ((i.val + 1*(m-1))%m) = _
      rw [Nat.one_mul,reduced c h]
    rw [j,← c.twist h i.val (NeZero.pos m)]
    have link : p.dst = (A.move 1 (A.walk p (i.val+(m-1)))).src := by
      rw [c.dst,Wheel.move_src,c.walk_src]
    rw [inv_product link,assoc (p := (A.move 1 (A.walk p (i.val+(m-1))))⁻¹)
      (q := p⁻¹) (r := p) link.symm rfl,Leg.inv_mul]
    exact stop_right link.symm
  obtain ⟨l⟩ := Fan.connected g eq
  exact ⟨u,seg l,rfl,rfl⟩

end Rotor

end
end Circuit
end OrientedLatticeShift
