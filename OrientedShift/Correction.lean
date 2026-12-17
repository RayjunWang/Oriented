import OrientedShift.Wheel
import Mathlib.Algebra.Group.Commute.Defs

/-! Correcting a cyclic path. The loop group will be abelian. A loop in
one block of a repeated family cancels the accumulated error. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg

variable {X : Type} [TopologicalSpace X] {x : X} {p : Leg X}
  {A : Wheel X} {n m : ℕ}

namespace Wheel.Step

theorem crossL (h : A.Step x p) (n : ℕ) (c : Loop x) :
    c.val.dst = (A.walk p n).src := c.dst.trans (h.walk_src n).symm

theorem crossR (h : A.Step x p) (n : ℕ) (c : Loop x) :
    (A.walk p n).dst = (A.move n c.val).src := h.end_join n c.src

theorem crossE (h : A.Step x p) (n : ℕ) (c : Loop x) :
    (A.move n c.val).dst = (A.walk p n).dst := by rw [move_dst,c.dst,h.walk_dst]

def around (h : A.Step x p) (n : ℕ) (c : Loop x) : Loop x where
  val := A.walk p n * A.move n c.val * (A.walk p n)⁻¹
  src := by rw [src_mul,src_mul,h.walk_src]
  dst := by
    rw [dst_mul (show (A.walk p n*A.move n c.val).dst = ((A.walk p n)⁻¹).src from
      (dst_mul (h.crossR n c)).trans (h.crossE n c)),dst_inv,h.walk_src]

theorem carry (h : A.Step x p) (n : ℕ) (c : Loop x) :
    (h.around n c).val * A.walk p n = A.walk p n * A.move n c.val := by
  let z := A.walk p n
  have l : (z*A.move n c.val).dst = z.dst := (dst_mul (h.crossR n c)).trans (h.crossE n c)
  change z * A.move n c.val * z⁻¹ * z = _
  rw [assoc (p := z * A.move n c.val) (q := z⁻¹) (r := z) l rfl,Leg.inv_mul,stop_right l]

theorem unique (h : A.Step x p) (n : ℕ) {c d : Loop x}
    (e : d.val * A.walk p n = A.walk p n * A.move n c.val) : h.around n c = d :=
  Loop.ext (right_cancel (h.crossL n _) (h.crossL n d) ((h.carry n c).trans e.symm))

def auto (h : A.Step x p) (n : ℕ) : Loop x →* Loop x where
  toFun := h.around n
  map_one' := by
    apply h.unique
    rw [Loop.val_one,move_stop,stop_left (h.walk_src n).symm,stop_right (h.walk_dst n)]
  map_mul' c d := by
    apply h.unique
    have link : (A.move n c.val).dst = (A.move n d.val).src :=
      (h.crossE n c).trans (h.crossR n d)
    rw [Loop.val_mul,Loop.val_mul,move_mul A _ (Loop.joint c d),
      assoc (Loop.joint _ _) (h.crossL n _),h.carry,
      ← assoc (h.crossL n _) (h.crossR n d),h.carry,assoc (h.crossR n c) link]

theorem conjugate (h : A.Step x p) (n : ℕ) (c : Loop x) :
    (h.auto n c).val * A.walk p n = A.walk p n * A.move n c.val := h.carry _ _

theorem auto_zero (h : A.Step x p) (c : Loop x) : h.auto 0 c = c := by
  apply h.unique
  rw [walk,h.src,move_zero,stop_right c.dst,stop_left c.src.symm]

theorem auto_add (h : A.Step x p) (i j : ℕ) (c : Loop x) :
    h.auto (i+j) c = h.auto i (h.auto j c) := by
  apply h.unique
  have a := h.end_join i (h.walk_src j)
  have b : (A.move i (h.auto j c).val).dst = (A.move i (A.walk p j)).src :=
    (h.crossE i _).trans a
  have d : (A.move i (A.walk p j)).dst = (A.move i (A.move j c.val)).src :=
    congrArg (A.act i) (h.crossR j c)
  rw [h.walk_add,← assoc (h.crossL i _) a,h.conjugate,
    assoc (h.crossR i _) b,← A.move_mul _ (h.crossL j _),h.conjugate,
    A.move_mul _ (h.crossR j _),← assoc a d,move_add]

theorem auto_comm (h : A.Step x p) (i j : ℕ) (c : Loop x) :
    h.auto i (h.auto j c) = h.auto j (h.auto i c) := by
  rw [← h.auto_add,← h.auto_add,Nat.add_comm]

/-- Insert a loop before taking the original step. -/
theorem adjust (h : A.Step x p) (c : Loop x) : A.Step x (c.val*p) :=
  ⟨(src_mul _ _).trans c.src,(dst_mul (c.dst.trans h.src.symm)).trans h.dst⟩

end Wheel.Step

/-- It suffices to use commutativity for loops at the selected point. -/
def Abelian (x : X) : Prop := ∀ g h : Loop x, g*h = h*g

namespace Wheel.Step

/-- Product along an arithmetic progression of translates. -/
def accum (h : A.Step x p) (d : ℕ) (c : Loop x) : ℕ → Loop x
  | 0 => 1
  | n+1 => accum h d c n * h.auto (n*d) c

theorem accum_mul (h : A.Step x p) (comm : Abelian x) (d : ℕ) (a b : Loop x) (n : ℕ) :
    h.accum d (a*b) n = h.accum d a n * h.accum d b n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum,accum,accum,ih,map_mul]
    rw [mul_assoc,← mul_assoc (h.accum d b n),comm (h.accum d b n) (h.auto _ a),
      mul_assoc,mul_assoc]

theorem accum_inv (h : A.Step x p) (comm : Abelian x) (d : ℕ) (a : Loop x) (n : ℕ) :
    h.accum d a⁻¹ n = (h.accum d a n)⁻¹ := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum,accum,ih,map_inv,mul_inv_rev,comm]

theorem accum_shift (h : A.Step x p) (d i : ℕ) (a : Loop x) (n : ℕ) :
    h.auto i (h.accum d a n) = h.accum d (h.auto i a) n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum,accum,map_mul,ih,h.auto_comm i]

theorem accum_add (h : A.Step x p) (d i j : ℕ) (a : Loop x) :
    h.accum d a (i+j) = h.accum d a i * h.auto (i*d) (h.accum d a j) := by
  induction j with
  | zero => simp [accum]
  | succ j ih =>
    rw [← Nat.add_assoc,accum,ih,accum,map_mul,mul_assoc,Nat.add_mul,h.auto_add]

theorem blocks (h : A.Step x p) (comm : Abelian x) (d n : ℕ) (a : Loop x) :
    h.accum 1 a (n*d) = h.accum 1 (h.accum d a n) d := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,accum,accum]
    induction d with
    | zero => rfl
    | succ d ih => rw [accum,map_one,mul_one,← ih]
  | succ n ih =>
    rw [Nat.succ_mul,h.accum_add,ih,Nat.mul_one,h.accum_shift,accum,
      h.accum_mul comm]

theorem adjusted (h : A.Step x p) (a : Loop x) (n : ℕ) :
    A.walk (a.val*p) n = (h.accum 1 a n).val * A.walk p n := by
  induction n with
  | zero =>
    rw [walk,walk,accum,Loop.val_one,src_mul,a.src,h.src]
    exact (stop_left (p := stop x) (x := x) rfl).symm
  | succ n ih =>
    have e := h.end_join n h.src
    have f : (A.move n a.val).dst = (A.move n p).src := (h.crossE n a).trans e
    rw [walk,ih,A.move_mul n (a.dst.trans h.src.symm),walk,accum,Nat.mul_one,Loop.val_mul,
      assoc (Loop.joint _ _) (show (h.auto n a).val.dst = (A.walk p n*A.move n p).src by
        rw [src_mul]; exact h.crossL n _),← assoc (h.crossL n (h.auto n a)) e,
      h.conjugate,assoc (h.crossR n a) f,
      assoc (h.crossL n _) (by rw [src_mul]; exact h.crossR n _)]

end Wheel.Step

namespace Wheel.Step

def lap (h : A.Step x p) (e : A.act m x = x) : Loop x :=
  ⟨A.walk p m,h.walk_src m,(h.walk_dst m).trans e⟩

@[simp] theorem lap_val (h : A.Step x p) (e : A.act m x = x) :
    (h.lap e).val = A.walk p m := rfl

theorem lap_invariant (h : A.Step x p) (e : A.act m x = x) (k : A.move m p = p) (n : ℕ) :
    h.auto n (h.lap e) = h.lap e := by
  have one : h.auto 1 (h.lap e) = h.lap e := by
    apply h.unique
    have kOne : A.move m (A.walk p 1) = A.walk p 1 := by rw [h.walk_one,k]
    rw [lap_val,← h.walk_add,Nat.add_comm,h.walk_add,kOne]
  induction n with
  | zero => exact h.auto_zero _
  | succ n ih => rw [h.auto_add,one,ih]

theorem lap_power (h : A.Step x p) (e : A.act m x = x) (k : A.move m p = p) (n : ℕ) :
    A.walk p (n*m) = ((h.lap e)^n).val := by
  induction n with
  | zero => rw [Nat.zero_mul,walk,h.src,pow_zero,Loop.val_one]
  | succ n ih =>
    have fix (i : ℕ) : A.move (i*m) p = p := by
      induction i with
      | zero => simp
      | succ i hi => rw [Nat.succ_mul,A.move_add,k,hi]
    have all (i : ℕ) : A.move (n*m) (A.walk p i) = A.walk p i := by
      induction i with
      | zero => rw [walk,move_stop,← move_src,fix]
      | succ i hi =>
        have z : A.move (n*m) (A.move i p) = A.move i p := by
          rw [← A.move_add,Nat.add_comm,A.move_add,fix]
        rw [walk,A.move_mul _ (h.end_join i h.src),hi,z]
    rw [Nat.succ_mul,h.walk_add,all,ih,pow_succ,Loop.val_mul,lap_val]

theorem full_lap (h : A.Step x p) (comm : Abelian x) (e : A.act m x = x)
    (k : A.move m p = p) (c : Loop x) (norm : h.accum m c m = h.lap e) :
    A.Closes x ((c⁻¹).val*p) (m*m) := by
  have a : h.accum 1 c (m*m) = (h.lap e)^m := by
    rw [h.blocks comm,norm]
    suffices ∀ i, h.accum 1 (h.lap e) i = (h.lap e)^i from this m
    intro i
    induction i with
    | zero => simp [accum]
    | succ i hi => rw [accum,h.lap_invariant e k,hi,pow_succ]
  refine ⟨h.adjust _,?_⟩
  rw [h.adjusted,h.accum_inv comm,a,h.lap_power e k,
    ← Loop.val_mul,inv_mul_cancel,Loop.val_one]

theorem auto_lap (h : A.Step x p) (comm : Abelian x) (e : A.act m x = x) (c : Loop x) :
    h.auto m c = Loop.send (A.act m) e c := by
  apply h.unique
  have l := congrArg Loop.val (comm (Loop.send (A.act m) e c) (h.lap e))
  exact l

end Wheel.Step

end
end Circuit
end OrientedLatticeShift
