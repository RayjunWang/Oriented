import OrientedShift.Leg
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-! Elementary rectangle identities, and the group of loops at a point. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Leg

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

/-- A continuous square gives two equal ways around its boundary. -/
theorem square (H : C(I × I,X)) (p q r s : C(I,X))
    (hp : ∀ t, H (0,t) = p t) (hq : ∀ t, H (t,1) = q t)
    (hr : ∀ t, H (t,0) = r t) (hs : ∀ t, H (1,t) = s t) :
    run p * run q = run r * run s := by
  let F : p.Homotopy s := ⟨H,hp,hs⟩
  let j : Path (0 : I) 1 := Path.id
  have l := seg_eq.mpr (Path.Homotopic.map_trans_evalAt F j)
  have a : seg (j.map (map_continuous p)) = run p := rfl
  have b : seg (j.map (map_continuous s)) = run s := rfl
  have c : seg (F.evalAt 0) = run r := by
    rw [← run_path]
    exact congrArg run (ContinuousMap.ext (fun t => hr t))
  have d : seg (F.evalAt 1) = run q := by
    rw [← run_path]
    exact congrArg run (ContinuousMap.ext (fun t => hq t))
  rwa [seg_trans,seg_trans,a,b,c,d] at l

theorem diagram (H : C(I × I,X)) {a b c d : X} (p : Path a b)
    (q : Path b c) (r : Path a d) (s : Path d c)
    (hp : ∀ t, H (0,t) = p t) (hq : ∀ t, H (t,1) = q t)
    (hr : ∀ t, H (t,0) = r t) (hs : ∀ t, H (1,t) = s t) :
    seg p * seg q = seg r * seg s := by
  simpa only [run_path] using square H p.toContinuousMap q.toContinuousMap
    r.toContinuousMap s.toContinuousMap hp hq hr hs

theorem across (H : C(I × I,X)) (p q : Path x y)
    (hp : ∀ t, H (0,t) = p t) (hq : ∀ t, H (1,t) = q t)
    (hx : ∀ t, H (t,0) = x) (hy : ∀ t, H (t,1) = y) :
    seg p = seg q := by
  have h := diagram H p (.refl y) (.refl x) q hp hy hx hq
  rwa [seg_const,seg_const,stop_left (src_seg _).symm,stop_right (dst_seg _)] at h

end Leg

open Leg

structure Loop {X : Type} [TopologicalSpace X] (x : X) where
  val : Leg X
  src : val.src = x
  dst : val.dst = x

namespace Loop
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

@[ext] theorem ext {p q : Loop x} (h : p.val = q.val) : p = q := by cases p; cases q; congr

theorem joint (p q : Loop x) : p.val.dst = q.val.src := p.dst.trans q.src.symm

instance : Group (Loop x) where
  mul p q := ⟨p.val*q.val,by rw [src_mul,p.src],(dst_mul (joint p q)).trans q.dst⟩
  one := ⟨stop x,rfl,rfl⟩
  inv p := ⟨p.val⁻¹,p.dst,p.src⟩
  mul_assoc p q r := ext (assoc (joint p q) (joint q r))
  one_mul p := ext (stop_left p.src.symm)
  mul_one p := ext (stop_right p.dst)
  inv_mul_cancel p := ext ((Leg.inv_mul p.val).trans (congrArg stop p.dst))

@[simp] theorem val_one : (1 : Loop x).val = stop x := rfl
@[simp] theorem val_mul (p q : Loop x) : (p*q).val = p.val*q.val := rfl
@[simp] theorem val_inv (p : Loop x) : (p⁻¹).val = p.val⁻¹ := rfl

def via (p : Path x x) : Loop x := ⟨seg p,rfl,rfl⟩

theorem onto (p : Loop x) : ∃ a : Path x x, via a = p := by
  obtain ⟨a,e⟩ := representative p.val p.src p.dst
  exact ⟨a,ext e⟩

@[simp] theorem via_val (p : Path x x) : (via p).val = seg p := rfl

def send (f : C(X,Y)) (e : f x = y) : Loop x →* Loop y where
  toFun p := ⟨push f p.val,by rw [src_push,p.src,e],by rw [dst_push,p.dst,e]⟩
  map_one' := ext (by change push f (stop x) = stop y; rw [push_stop,e])
  map_mul' p q := ext (push_mul f (joint p q))

@[simp] theorem send_val (f : C(X,Y)) (e : f x = y) (p : Loop x) :
    (send f e p).val = push f p.val := rfl

theorem send_comp (f : C(X,Y)) (g : C(Y,Z)) (e : f x = y) (h : g y = z) (p : Loop x) :
    send g h (send f e p) = send (g.comp f) ((congrArg g e).trans h) p :=
  ext (push_comp _ _ _).symm

end Loop

end
end Circuit
end OrientedLatticeShift
