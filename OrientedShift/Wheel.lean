import OrientedShift.Square

/-! A cyclic action together with paths from a point to its translates.
All indices are nonnegative and we keep track of a period separately. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section

open Leg

structure Wheel (X : Type) [TopologicalSpace X] where
  act : ℕ → C(X,X)
  zero : act 0 = ContinuousMap.id X
  add : ∀ i j, act (i+j) = (act i).comp (act j)

namespace Wheel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Wheel X} {B : Wheel Y} {x : X} {y : Y} {p q : Leg X} {m n : ℕ}

attribute [simp] Wheel.zero

theorem at_add (A : Wheel X) (i j : ℕ) (x : X) :
    A.act (i+j) x = A.act i (A.act j x) := by rw [A.add]; rfl

theorem apply_zero (A : Wheel X) (x : X) : A.act 0 x = x := by simp

def Period (A : Wheel X) (m : ℕ) : Prop := A.act m = ContinuousMap.id X

theorem Period.id (h : A.Period m) : A.act m = ContinuousMap.id X := h

theorem Period.back (h : A.Period m) (x : X) : A.act m x = x := by rw [h.id]; rfl

theorem Period.skip (h : A.Period m) (n : ℕ) : A.act (n+m) = A.act n := by
  rw [A.add,h.id]; rfl

theorem Period.mul (h : A.Period m) (n : ℕ) : A.Period (n*m) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact A.zero
  | succ n ih => rw [Nat.succ_mul]; exact (h.skip _).trans ih

theorem Period.dvd (h : A.Period m) (he : m ∣ n) : A.Period n := by
  obtain ⟨i,rfl⟩ := he
  rw [Nat.mul_comm]; exact h.mul i

theorem Period.mod (h : A.Period m) (n : ℕ) : A.act (n % m) = A.act n := by
  exact ((h.dvd (dvd_mul_right m (n/m))).skip _).symm.trans
    (congrArg A.act (Nat.mod_add_div n m))

def power (f : C(X,X)) : Wheel X where
  act n := ⟨f^[n],f.continuous.iterate n⟩
  zero := rfl
  add i j := ContinuousMap.ext (fun x => Function.iterate_add_apply f i j x)

def move (A : Wheel X) (n : ℕ) (p : Leg X) := push (A.act n) p

@[simp] theorem move_src (A : Wheel X) (n : ℕ) (p : Leg X) :
    (A.move n p).src = A.act n p.src := rfl
@[simp] theorem move_dst (A : Wheel X) (n : ℕ) (p : Leg X) :
    (A.move n p).dst = A.act n p.dst := rfl

theorem move_add (A : Wheel X) (i j : ℕ) (p : Leg X) :
    A.move (i+j) p = A.move i (A.move j p) := by rw [move,A.add,push_comp]; rfl

@[simp] theorem move_zero (A : Wheel X) (p : Leg X) : A.move 0 p = p := by simp [move]

theorem Period.move (h : A.Period m) (p : Leg X) : A.move m p = p := by
  simp [Wheel.move,h.id]

theorem move_mul (A : Wheel X) (i : ℕ) (e : p.dst = q.src) :
    A.move i (p*q) = A.move i p * A.move i q := push_mul _ e

@[simp] theorem move_stop (A : Wheel X) (i : ℕ) (x : X) :
    A.move i (stop x) = stop (A.act i x) := rfl

@[simp] theorem move_inv (A : Wheel X) (i : ℕ) (p : Leg X) :
    A.move i p⁻¹ = (A.move i p)⁻¹ := push_inv _ _

structure Step (A : Wheel X) (x : X) (p : Leg X) : Prop where
  src : p.src = x
  dst : p.dst = A.act 1 x

/-- The arc from the base point to its n-th translate. -/
def walk (A : Wheel X) (p : Leg X) : ℕ → Leg X
  | 0 => stop p.src
  | n+1 => walk A p n * A.move n p

theorem Step.walk_src (h : A.Step x p) (n : ℕ) : (A.walk p n).src = x := by
  induction n with
  | zero => simp [walk,h.src]
  | succ n ih => rw [walk,src_mul,ih]

theorem Step.walk_dst (h : A.Step x p) (n : ℕ) : (A.walk p n).dst = A.act n x := by
  induction n with
  | zero => simp [walk,h.src]
  | succ n ih =>
    rw [walk,dst_mul (q := A.move n p) (ih.trans (by rw [move_src,h.src])),
      move_dst,h.dst,at_add]

theorem Step.end_join (h : A.Step x p) (n : ℕ) {r : Leg X} (e : r.src = x) :
    (A.walk p n).dst = (A.move n r).src := by rw [h.walk_dst,move_src,e]

theorem Step.walk_one (_h : A.Step x p) : A.walk p 1 = p := by
  rw [walk,walk,move_zero,stop_self]

theorem Step.walk_add (h : A.Step x p) (i j : ℕ) :
    A.walk p (i+j) = A.walk p i * A.move i (A.walk p j) := by
  induction j with
  | zero =>
    rw [Nat.add_zero,walk,move_stop,h.src,stop_right (h.walk_dst i)]
  | succ j ih =>
    rw [← Nat.add_assoc,walk,ih,walk,A.move_mul _ (h.end_join _ h.src),
      A.move_add,assoc (h.end_join i (h.walk_src j))
        (show (A.move i (A.walk p j)).dst = (A.move i (A.move j p)).src from
          congrArg (A.act i) (h.end_join _ h.src))]

structure Closes (A : Wheel X) (x : X) (p : Leg X) (m : ℕ) : Prop extends A.Step x p where
  loop : A.walk p m = stop x

theorem Closes.skip (c : A.Closes x p m) (h : A.Period m) (n : ℕ) :
    A.walk p (n+m) = A.walk p n := by
  rw [Nat.add_comm,c.walk_add,c.loop,h.move,stop_left (c.walk_src n).symm]

theorem Closes.times (c : A.Closes x p m) (h : A.Period m) (n : ℕ) :
    A.Closes x p (n*m) := by
  induction n with
  | zero => exact ⟨c.toStep,by simp [walk,c.src]⟩
  | succ n ih => exact ⟨c.toStep,by rw [Nat.succ_mul,c.skip h,ih.loop]⟩

def Equivariant (A : Wheel X) (B : Wheel Y) (f : C(X,Y)) : Prop :=
  ∀ n x, f (A.act n x) = B.act n (f x)

theorem Equivariant.move {f : C(X,Y)} (e : Equivariant A B f) (i : ℕ) (p : Leg X) :
    push f (A.move i p) = B.move i (push f p) := by
  have k : f.comp (A.act i) = (B.act i).comp f := ContinuousMap.ext (e i)
  rw [Wheel.move,Wheel.move,← push_comp,k,push_comp]

theorem Step.map (h : A.Step x p) {f : C(X,Y)} (e : Equivariant A B f) :
    B.Step (f x) (push f p) :=
  ⟨by rw [src_push,h.src],by rw [dst_push,h.dst,e 1]⟩

theorem Step.walk_map (h : A.Step x p) {f : C(X,Y)} (e : Equivariant A B f) (i : ℕ) :
    B.walk (push f p) i = push f (A.walk p i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk,walk,ih,push_mul f (h.end_join _ h.src),e.move]

theorem Closes.map (c : A.Closes x p m) {f : C(X,Y)} (e : Equivariant A B f) :
    B.Closes (f x) (push f p) m :=
  ⟨c.toStep.map e,by rw [c.walk_map e,c.loop,push_stop]⟩

theorem Closes.cross (c : A.Closes x p m) (h : A.Period m) (i : ℕ) (hm : 0 < m) :
    A.walk p (i+m-1) * A.move (i+m-1) p = A.walk p i := by
  rw [← walk, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega), c.skip h]

theorem Closes.twist (c : A.Closes x p m) (h : A.Period m) (i : ℕ) (hm : 0 < m) :
    p * A.move 1 (A.walk p (i+(m-1))) = A.walk p i := by
  have a := c.walk_add 1 (i+(m-1))
  rw [c.walk_one,show 1 + (i+(m-1)) = i+m by omega,c.skip h] at a
  exact a.symm

end Wheel

end
end Circuit
end OrientedLatticeShift
