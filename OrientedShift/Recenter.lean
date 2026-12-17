import OrientedShift.Fan

/-! Changing the initial fan. A loop through a fan can be moved to the
fixed-tip fiber by retracting along a chosen arm. Moving the initial
point at the same time preserves the translated product. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg


variable {X : Type} [TopologicalSpace X] {x y : X} {p q k : Leg X}
  {A : Wheel X} {n m : ℕ}

namespace Wheel.Step

def replaceBase (A : Wheel X) (p k : Leg X) := k⁻¹ * (p * A.move 1 k)

theorem replace_join (h : A.Step x p) (a : k.src = x) : p.dst = (A.move 1 k).src := by
  rw [h.dst,move_src,a]

theorem replace_step (h : A.Step x p) (a : k.src = x) (b : k.dst = y) :
    A.Step y (replaceBase A p k) := by
  have e : (k⁻¹).dst = (p * A.move 1 k).src := by rw [dst_inv,src_mul,a,h.src]
  exact ⟨by rw [replaceBase,src_mul,src_inv,b],
    by rw [replaceBase,dst_mul e,dst_mul (h.replace_join a),move_dst,b]⟩

theorem replace_once (h : A.Step x p) (a : k.src = x) :
    k * replaceBase A p k = p * A.move 1 k := by
  have e : (k⁻¹).dst = (p * A.move 1 k).src := by rw [dst_inv,src_mul,a,h.src]
  rw [replaceBase,← assoc (src_inv k).symm e,Leg.mul_inv,stop_left (p := p * A.move 1 k)
    (by rw [src_mul,a,h.src])]

theorem replace_all (h : A.Step x p) (a : k.src = x) (n : ℕ) :
    k * A.walk (replaceBase A p k) n = A.walk p n * A.move n k := by
  have g := h.replace_step a rfl
  induction n with
  | zero =>
    rw [walk,walk,A.move_zero,stop_right g.src.symm,stop_left (h.src.trans a.symm)]
  | succ n ih =>
    have u := g.end_join n g.src
    have v := h.end_join n a
    have w : (A.move n k).dst = (A.move n (replaceBase A p k)).src := by
      rw [move_src,move_dst,g.src]
    have d : (A.move n p).dst = (A.move n (A.move 1 k)).src :=
      congrArg (A.act n) (h.replace_join a)
    rw [walk,← assoc (g.walk_src n).symm u,ih,assoc v w,
      ← A.move_mul n g.src.symm,h.replace_once a,A.move_mul n (h.replace_join a),
      ← assoc (h.end_join n h.src) d,← A.move_add,← walk]

theorem retarget (h : A.Step x p) (per : A.Period m)
    {f : C(X,X)} (H : (ContinuousMap.id X).Homotopy f) :
    ∃ q, A.Step (f x) q ∧ A.walk q m = push f (A.walk p m) := by
  let k := seg (H.evalAt x)
  have a : k.src = x := rfl
  have b : k.dst = f x := rfl
  have g := h.replace_step a b
  refine ⟨_,g,?_⟩
  apply cancel (p := k) (b.trans (g.walk_src _).symm)
    (show k.dst = (push f (A.walk p m)).src by rw [src_push,h.walk_src,b])
  rw [h.replace_all a,per.move]
  have e := natural H (h.walk_src m) ((h.walk_dst m).trans (per.back _))
  rwa [push_id] at e

end Wheel.Step

namespace Fan
variable {ι : Type} {b : ι → X} {W : Wheel (Fan b)} {u : Fan b} {l : Leg (Fan b)}

theorem in_fiber (h : W.Step u l) (per : W.Period m) (j : ι) :
    ∃ (v : Fiber b (b j)) (q : Leg (Fan b)) (z : Loop v),
      W.Step (incl b (b j) v) q ∧ W.walk q m = push (incl b (b j)) z.val := by
  let H := ((retract b j).trans (unpause b)).symm
  obtain ⟨q,hq,e⟩ := h.retarget per H
  let z := h.lap (per.back _)
  refine ⟨back b j u,q,Loop.send (back b j) rfl z,hq,?_⟩
  rw [e,Loop.send_val,push_comp]
  rfl

end Fan

end
end Circuit
end OrientedLatticeShift
