import OrientedShift.Correction
import Mathlib.Topology.Homotopy.Product

/-! Loop groups of path spaces are abelian. We use a square with
horizontal concatenation, and change the base point along a path. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section

open Leg
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y : X} {f g : C(X,Y)}

namespace Leg

theorem natural (H : f.Homotopy g) {p : Leg X} (a : p.src = x) (b : p.dst = y) :
    push f p * seg (H.evalAt y) = seg (H.evalAt x) * push g p := by
  obtain ⟨q,rfl⟩ := representative p a b
  simpa only [seg_trans,seg_map] using
    seg_eq.mpr (Path.Homotopic.map_trans_evalAt H q)

end Leg

namespace Loop

def change (p : Leg X) (a : p.src = x) (b : p.dst = y) (g : Loop x) : Loop y where
  val := p⁻¹*g.val*p
  src := by rw [src_mul,src_mul,src_inv,b]
  dst := by
    have e : (p⁻¹).dst = g.val.src := a.trans g.src.symm
    rw [dst_mul (show (p⁻¹*g.val).dst = p.src from
      (dst_mul e).trans (g.dst.trans a.symm)),b]

theorem change_eq (p : Leg X) (a : p.src = x) (b : p.dst = y) (g : Loop x) :
    p*(change p a b g).val = g.val*p := by
  have e : (p⁻¹).dst = g.val.src := a.trans g.src.symm
  change p*(p⁻¹*g.val*p) = _
  rw [assoc e (g.dst.trans a.symm),
    ← assoc (src_inv p).symm (show (p⁻¹).dst = (g.val*p).src by rw [src_mul,e]),
    Leg.mul_inv,stop_left (p := g.val*p) (by rw [src_mul,a,g.src])]

theorem change_mul (p : Leg X) (a : p.src = x) (b : p.dst = y) (g k : Loop x) :
    change p a b (g*k) = change p a b g * change p a b k := by
  have e (u : Loop y) : p.dst = u.val.src := b.trans u.src.symm
  apply Loop.ext
  apply cancel (e _) (e _)
  rw [change_eq,val_mul,val_mul,← assoc (e _) (joint _ _),change_eq,
    assoc (g.dst.trans a.symm) (e _),change_eq,assoc (joint _ _) (k.dst.trans a.symm)]

theorem change_injective (p : Leg X) (a : p.src = x) (b : p.dst = y) :
    Function.Injective (change p a b) := by
  intro g h eq
  apply Loop.ext
  apply right_cancel (g.dst.trans a.symm) (h.dst.trans a.symm)
  rw [← change_eq p a b,← change_eq p a b h,eq]

end Loop

theorem Abelian.via {x y : X} (hy : Abelian y) (p : Leg X) (a : p.src = x) (b : p.dst = y) :
    Abelian x := by
  intro g h
  apply Loop.change_injective p a b
  rw [Loop.change_mul,Loop.change_mul,hy]

theorem homotopy_inj (h : f.Homotopy g) (x : X)
    (hg : Function.Injective (Loop.send g (x := x) rfl)) :
    Function.Injective (Loop.send f (x := x) rfl) := by
  intro u v e
  apply hg
  have eq : push f u.val = push f v.val := congrArg Loop.val e
  apply Loop.ext
  apply cancel (p := seg (h.evalAt x)) (by simp [u.src]) (by simp [v.src])
  exact (natural h u.src u.dst).symm.trans
    ((congrArg (· * seg (h.evalAt x)) eq).trans (natural h v.src v.dst))

theorem Abelian.pull (x : X) (f : C(X,Y)) (h : Abelian (f x))
    (inj : Function.Injective (Loop.send f (x := x) rfl)) : Abelian x := by
  intro a b
  apply inj
  rw [map_mul,map_mul,h]

theorem recover {f : C(X,Y)} {g : C(Y,X)} {r : C(X,X)}
    (a : (g.comp f).Homotopy r) (b : r.Homotopy (ContinuousMap.id X)) (x : X) :
    Function.Injective (Loop.send f (x := x) rfl) := by
  have hi : Function.Injective (Loop.send (ContinuousMap.id X) (x := x) rfl) := by
    intro u v eq
    apply Loop.ext
    simpa only [Loop.send_val,push_id] using congrArg Loop.val eq
  intro u v e
  apply homotopy_inj a x (homotopy_inj b x hi)
  apply Loop.ext
  simp only [Loop.send_val,push_comp]
  exact congrArg (push g) (congrArg Loop.val e)

/-- Slow every path down in the same way, by inserting a pause at the end. -/
def pace (t : I) : Path (0 : I) 1 := (Path.Homotopy.transRefl Path.id).eval t

theorem pace_cont : Continuous (fun z : I × I => pace z.1 z.2) :=
  (Path.Homotopy.transRefl Path.id).continuous

theorem pace_zero (p : Path x y) (t : I) : p (pace 0 t) = (p.trans (.refl y)) t := by
  rw [pace,Path.Homotopy.eval_zero]
  simp only [Path.trans_apply,Path.id_apply,Path.refl_apply]
  split <;> simp

theorem pace_one (p : Path x y) (t : I) : p (pace 1 t) = p t := by
  rw [pace,Path.Homotopy.eval_one]; rfl

namespace Curve

variable {z : X}

def append (x : X) (q : Path y z) : C(Path x y,Path x z) :=
  ⟨fun p => p.trans q,by fun_prop⟩

def late (x y : X) : C(Path x y,Path x y) := append x (Path.refl y)

def early (x y : X) : C(Path x y,Path x y) :=
  ⟨fun p => (Path.refl x).trans p,by fun_prop⟩

theorem continuous_pace (x y : X) (c : I → I → I)
    (hc : Continuous (fun z : I × I => c z.1 z.2)) :
    Continuous (fun u : (I × Path x y) × I => u.1.2 (c u.1.1 u.2)) := by
  have h₁ : Continuous (fun u : (I × Path x y) × I => u.1.2) := by fun_prop
  have h₂ := hc.comp (show Continuous (fun u : (I × Path x y) × I => (u.1.1,u.2)) from by fun_prop)
  exact h₁.eval h₂

def pause (x y : X) : (late x y).Homotopy (ContinuousMap.id _) where
  toFun u := u.2.reparam (pace u.1) (pace u.1).continuous (pace u.1).source (pace u.1).target
  map_zero_left p := Path.ext (funext (pace_zero p))
  map_one_left p := Path.ext (funext (pace_one p))
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun u : (I × Path x y) × I => u.1.2 (pace u.1.1 u.2)
    exact continuous_pace x y (fun t s => pace t s) pace_cont

def beginPause (x y : X) : (early x y).Homotopy (ContinuousMap.id _) where
  toFun u := ((pause y x (u.1,u.2.symm))).symm
  map_zero_left p := by rw [ContinuousMap.Homotopy.apply_zero]; simp [late,early,append]
  map_one_left p := by rw [ContinuousMap.Homotopy.apply_one]; simp
  continuous_toFun := Path.continuous_symm.comp ((pause y x).continuous.comp
    (continuous_fst.prodMk (Path.continuous_symm.comp continuous_snd)))

theorem fixed_run (H : f.Homotopy g) (p : Path x x) (h : ∀ t, H (t,x) = f x) :
    push f (seg p) = push g (seg p) := by
  have e := natural H (src_seg p) (dst_seg p)
  have k : seg (H.evalAt x) = stop (f x) := of_eq (q := Path.refl (f x)) h
  have l : f x = g x := by simpa using (h 1).symm
  rw [k,stop_right (by rw [dst_push,dst_seg]),
    stop_left (by rw [src_push,src_seg,l])] at e
  exact e

theorem constant (x : X) : Abelian (Path.refl x) := by
  intro a b
  obtain ⟨p,rfl⟩ := Loop.onto a
  obtain ⟨q,rfl⟩ := Loop.onto b
  let H : C(I × I,Path x x) := ⟨fun z => (p z.2).trans (q z.1),by fun_prop⟩
  have e := square H ((late x x).comp p.toContinuousMap) ((early x x).comp q.toContinuousMap)
    ((early x x).comp q.toContinuousMap) ((late x x).comp p.toContinuousMap)
    (fun t => by simp [H,late,append]) (fun t => by simp [H,early])
    (fun t => by simp [H,early]) (fun t => by simp [H,late,append])
  have k : ∀ t, pause x x (t,.refl x) = late x x (.refl x) := by
    intro t
    rw [show late x x (.refl x) = .refl x from Path.refl_trans_refl]
    ext; rfl
  have l : ∀ t, beginPause x x (t,.refl x) = early x x (.refl x) := by
    intro t
    rw [show early x x (.refl x) = .refl x from Path.refl_trans_refl]
    ext; rfl
  apply Loop.ext
  simpa only [← push_run,run_path,fixed_run _ p k,fixed_run _ q l,push_id,Loop.val_mul,
    Loop.via_val] using e

def twice (x : X) (q : Path y z) :
    ((append x q.symm).comp (append x q)).Homotopy (append x (q.trans q.symm)) where
  toFun u := (Path.Homotopy.transAssoc u.2 q q.symm).eval u.1
  map_zero_left _ := Path.Homotopy.eval_zero _
  map_one_left _ := Path.Homotopy.eval_one _
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    let S := (Path.Homotopy.reparam Path.id
      (fun t => ⟨Path.Homotopy.transAssocReparamAux t,Path.Homotopy.transAssocReparamAux_mem_I t⟩)
      (by fun_prop) (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
      (Subtype.ext Path.Homotopy.transAssocReparamAux_one)).symm
    change Continuous fun u : (I × Path x y) × I =>
      (u.1.2.trans (q.trans q.symm)) (S (u.1.1,u.2))
    fun_prop

def slide {p q : Path y z} (x : X) (e : p.Homotopy q) :
    (append x p).Homotopy (append x q) where
  toFun u := u.2.trans (e.eval u.1)
  map_zero_left p := by rw [Path.Homotopy.eval_zero]; rfl
  map_one_left p := by rw [Path.Homotopy.eval_one]; rfl
  continuous_toFun := by
    have hc : Continuous e.eval := Path.continuous_uncurry_iff.mp e.continuous
    exact continuous_snd.path_trans (hc.comp continuous_fst)

theorem at_path (p : Path x y) : Abelian p := by
  have inj := recover ((twice x p.symm).trans
    (slide x (Path.Homotopy.reflTransSymm p.symm).symm)) (pause x y) p
  apply Abelian.pull p (append x p.symm) _ inj
  let e := (Path.Homotopy.reflTransSymm p).symm
  let q : Path (p.trans p.symm) (Path.refl x) :=
    ⟨⟨e.eval,Path.continuous_uncurry_iff.mp e.continuous⟩,
      e.eval_zero,e.eval_one⟩
  exact (constant x).via (seg q) rfl rfl

end Curve

variable {ι : Type} {V : ι → Type} [∀ i, TopologicalSpace (V i)] {v : ∀ i, V i}

def proj (V : ι → Type) [∀ i, TopologicalSpace (V i)] (i : ι) : C((∀ i, V i),V i) :=
  ⟨fun a => a i,continuous_apply i⟩

theorem Loop.pi_ext {u w : Loop v}
    (h : ∀ i, Loop.send (proj V i) rfl u = Loop.send (proj V i) rfl w) :
    u = w := by
  obtain ⟨p,rfl⟩ := Loop.onto u
  obtain ⟨q,rfl⟩ := Loop.onto w
  apply Loop.ext
  rw [Loop.via_val,Loop.via_val,seg_eq,← Path.Homotopic.Quotient.eq]
  refine (Path.Homotopic.pi_proj _).symm.trans (Eq.trans ?_ (Path.Homotopic.pi_proj _))
  apply congrArg Path.Homotopic.pi
  funext i
  have z := congrArg Loop.val (h i)
  change seg (p.map (proj V i).continuous) = seg (q.map (proj V i).continuous) at z
  exact Path.Homotopic.Quotient.eq.mpr (seg_eq.mp z)

theorem Abelian.pi (h : ∀ i, Abelian (v i)) : Abelian v := by
  intro a b
  apply Loop.pi_ext
  intro i
  rw [map_mul,map_mul]
  exact h i _ _

end
end Circuit
end OrientedLatticeShift
