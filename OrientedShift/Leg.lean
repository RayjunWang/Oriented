import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Homotopy.Affine

/-! Endpoint bookkeeping for paths modulo homotopy relative to the endpoints.
We use left-to-right concatenation. All product laws below have the
corresponding endpoint hypotheses. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev ClassOf {W : Type} [TopologicalSpace W] (a b : W) := Path.Homotopic.Quotient a b

structure Leg (X : Type) [TopologicalSpace X] where
  src : X
  dst : X
  cl : ClassOf src dst

namespace Leg

open Path.Homotopic.Quotient

def stop (x : X) : Leg X := ⟨x,x,Path.Homotopic.Quotient.refl x⟩

def seg {x y : X} (p : Path x y) : Leg X := ⟨x,y,Path.Homotopic.Quotient.mk p⟩

def run (p : C(I,X)) : Leg X := seg (show Path (p 0) (p 1) from ⟨p,rfl,rfl⟩)

def push (f : C(X,Y)) (p : Leg X) : Leg Y := ⟨f p.src,f p.dst,p.cl.map f⟩

instance : Inv (Leg X) where
  inv p := ⟨p.dst,p.src,p.cl.symm⟩

open Classical in
def product (p q : Leg X) : Leg X := if e : p.dst = q.src then
    ⟨p.src,q.dst,p.cl.trans (q.cl.cast e rfl)⟩ else p

instance : Mul (Leg X) := ⟨product⟩

variable {u v w x y z : X} {p q r s : Leg X}

theorem repr (p : Leg X) : ∃ a : Path p.src p.dst, seg a = p := by
  obtain ⟨a,h⟩ := Path.Homotopic.Quotient.mk_surjective p.cl
  exact ⟨a,by simp [seg,h]⟩

theorem seg_eq {a b : Path x y} : seg a = seg b ↔ a.Homotopic b := by
  simp only [seg,Leg.mk.injEq,heq_eq_eq,Path.Homotopic.Quotient.eq,true_and]

@[simp] theorem src_stop (x : X) : (stop x).src = x := rfl
@[simp] theorem dst_stop (x : X) : (stop x).dst = x := rfl
@[simp] theorem src_seg (p : Path x y) : (seg p).src = x := rfl
@[simp] theorem dst_seg (p : Path x y) : (seg p).dst = y := rfl
@[simp] theorem src_run (p : C(I,X)) : (run p).src = p 0 := rfl
@[simp] theorem dst_run (p : C(I,X)) : (run p).dst = p 1 := rfl
@[simp] theorem src_inv (p : Leg X) : (p⁻¹).src = p.dst := rfl
@[simp] theorem dst_inv (p : Leg X) : (p⁻¹).dst = p.src := rfl
@[simp] theorem src_push (f : C(X,Y)) (p : Leg X) : (push f p).src = f p.src := rfl
@[simp] theorem dst_push (f : C(X,Y)) (p : Leg X) : (push f p).dst = f p.dst := rfl

@[simp] theorem src_mul (p q : Leg X) : (p*q).src = p.src := by
  change (product p q).src = _
  unfold product
  split <;> rfl

theorem dst_mul (e : p.dst = q.src) : (p*q).dst = q.dst := by
  change (product p q).dst = _
  rw [product,dif_pos e]

theorem join (a : ClassOf u v) (b : ClassOf v w) :
    (⟨u,v,a⟩ : Leg X) * ⟨v,w,b⟩ = ⟨u,w,a.trans b⟩ := by
  change product _ _ = _
  simp only [product, dif_pos,cast_rfl_rfl]

theorem assoc (e : p.dst = q.src) (f : q.dst = r.src) : p*q*r = p*(q*r) := by
  obtain ⟨a,b,p⟩ := p
  obtain ⟨c,d,q⟩ := q
  obtain ⟨g,h,r⟩ := r
  change b = c at e
  change d = g at f
  subst c g
  rw [join,join,join,join,trans_assoc]

@[simp] theorem self_stop (p : Leg X) : p * stop p.dst = p := by
  cases p
  simp [stop,join]

@[simp] theorem stop_self (p : Leg X) : stop p.src * p = p := by
  cases p
  simp [stop,join]

theorem stop_left (e : x = p.src) : stop x * p = p := by rw [e,stop_self]

theorem stop_right (e : p.dst = x) : p * stop x = p := by rw [← e,self_stop]

@[simp] theorem inv_stop (x : X) : (stop x)⁻¹ = stop x := rfl

@[simp] theorem inv_inv (p : Leg X) : p⁻¹⁻¹ = p := by
  obtain ⟨a,b,p⟩ := p
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    change (⟨a,b,Path.Homotopic.Quotient.mk p.symm.symm⟩ : Leg X) = _
    rw [Path.symm_symm]

theorem inv_eq (p : Leg X) : p⁻¹ = ⟨p.dst,p.src,p.cl.symm⟩ := rfl

@[simp] theorem mul_inv (p : Leg X) : p*p⁻¹ = stop p.src := by
  cases p; simp [inv_eq,join,stop]

@[simp] theorem inv_mul (p : Leg X) : p⁻¹*p = stop p.dst := by
  cases p; simp [inv_eq,join,stop]

theorem cancel_left (e : p.dst = q.src) : p⁻¹ * (p*q) = q := by
  rw [← assoc (dst_inv p) e,inv_mul,stop_left e]

theorem cancel_right (e : p.dst = q.src) : p*q*q⁻¹ = p := by
  rw [assoc e (src_inv q).symm,mul_inv,stop_right e]

theorem cancel (e : p.dst = q.src) (f : p.dst = r.src) (h : p*q = p*r) : q = r :=
  (cancel_left e).symm.trans ((congrArg (p⁻¹ * ·) h).trans (cancel_left f))

theorem right_cancel (e : q.dst = p.src) (f : r.dst = p.src) (h : q*p = r*p) : q = r :=
  (cancel_right e).symm.trans ((congrArg (· * p⁻¹) h).trans (cancel_right f))

theorem inv_product (e : p.dst = q.src) : (p*q)⁻¹ = q⁻¹*p⁻¹ := by
  apply cancel (p := p*q) (r := q⁻¹*p⁻¹) (src_inv _).symm (by rw [src_mul,src_inv,dst_mul e])
  rw [mul_inv,← assoc ((dst_mul e).trans (src_inv q).symm) (show (q⁻¹).dst = (p⁻¹).src from e.symm),
    cancel_right e,mul_inv,src_mul]

@[simp] theorem seg_const (x : X) : seg (Path.refl x) = stop x := rfl

@[simp] theorem seg_rev (p : Path x y) : seg p.symm = (seg p)⁻¹ := rfl

@[simp] theorem seg_trans (p : Path x y) (q : Path y z) :
    seg (p.trans q) = seg p * seg q := by
  simp only [seg,join,mk_trans]

@[simp] theorem seg_cast (p : Path x y) (hx : u = x) (hy : v = y) :
    seg (p.cast hx hy) = seg p := by subst u v; rfl

@[simp] theorem seg_map (f : C(X,Y)) (p : Path x y) :
    seg (p.map f.continuous) = push f (seg p) := rfl

@[simp] theorem run_const (x : X) : run (ContinuousMap.const I x) = stop x := rfl

theorem run_path (p : Path x y) : run p.toContinuousMap = seg p := by
  change seg (p.cast p.source p.target) = _
  exact seg_cast _ _ _

theorem of_eq {p : Path x y} {q : Path u v} (h : ∀ t, p t = q t) : seg p = seg q := by
  have he : x = u := p.source.symm.trans ((h 0).trans q.source)
  have hf : y = v := p.target.symm.trans ((h 1).trans q.target)
  subst u v
  rw [show p = q from Path.ext (funext h)]

theorem representative (p : Leg X) (hx : p.src = x) (hy : p.dst = y) :
    ∃ a : Path x y, seg a = p := by subst x y; exact repr p

@[simp] theorem push_stop (f : C(X,Y)) (x : X) : push f (stop x) = stop (f x) := rfl

@[simp] theorem push_inv (f : C(X,Y)) (p : Leg X) : push f p⁻¹ = (push f p)⁻¹ := by
  obtain ⟨a,ha⟩ := repr p
  rw [← ha]
  rfl

@[simp] theorem push_id (p : Leg X) : push (ContinuousMap.id X) p = p := by
  obtain ⟨a,ha⟩ := repr p
  rw [← ha]
  rfl

theorem push_mul (f : C(X,Y)) (e : p.dst = q.src) : push f (p*q) = push f p * push f q := by
  obtain ⟨a,b,p⟩ := p
  obtain ⟨c,d,q⟩ := q
  change b = c at e
  subst c
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      change push f (seg p * seg q) = push f (seg p) * push f (seg q)
      rw [← seg_trans,← seg_map,Path.map_trans,seg_trans,seg_map,seg_map]

theorem push_comp (f : C(X,Y)) (g : C(Y,Z)) (p : Leg X) :
    push (g.comp f) p = push g (push f p) := by
  obtain ⟨a,ha⟩ := repr p
  rw [← ha]
  rfl

theorem push_run (f : C(X,Y)) (p : C(I,X)) :
    push f (run p) = run (f.comp p) := rfl

end Leg

end
end Circuit
end OrientedLatticeShift
