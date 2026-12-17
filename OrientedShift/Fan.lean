import OrientedShift.LoopSpace

/-! Families of paths from specified anchors to a common, variable endpoint.
Projection to that endpoint is nullhomotopic via any one path. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι κ : Type}

structure Fan (b : ι → X) where
  tip : X
  arm : ∀ i, Path (b i) tip

namespace Fan
variable {b : ι → X} {c : κ → X} {x y : X}

def view (u : Fan b) : X × (ι → C(I,X)) :=
  (u.tip,fun i => (u.arm i).toContinuousMap)

instance : TopologicalSpace (Fan b) := TopologicalSpace.induced view inferInstance

@[ext] theorem ext {u v : Fan b} (ht : u.tip = v.tip) (ha : ∀ i t, u.arm i t = v.arm i t) :
    u = v := by
  obtain ⟨u,p⟩ := u
  obtain ⟨v,q⟩ := v
  change u = v at ht
  subst v
  exact congrArg (Fan.mk u) (funext fun i => Path.ext (funext (ha i)))

theorem cont_view : Continuous (view (b := b)) := continuous_induced_dom
@[fun_prop] theorem cont_tip : Continuous (tip (b := b)) := continuous_fst.comp cont_view

theorem cont_arm (i : ι) : Continuous (fun z : Fan b × I => z.1.arm i z.2) := by
  have h : Continuous (fun u : Fan b => (u.arm i).toContinuousMap) :=
    (continuous_apply i).comp (continuous_snd.comp cont_view)
  exact (h.comp continuous_fst).eval continuous_snd

theorem cont {f : Y → Fan b} (h : Continuous fun y => (f y).tip)
    (k : ∀ i, Continuous fun z : Y × I => (f z.1).arm i z.2) : Continuous f := by
  apply continuous_induced_rng.mpr
  exact h.prodMk (continuous_pi (fun i => ContinuousMap.continuous_of_continuous_uncurry
    (fun y => ((f y).arm i).toContinuousMap) (k i)))

def point (b : ι → X) : C(Fan b,X) := ⟨tip,cont_tip⟩

def cone (b : ι → X) (i : ι) :
    (ContinuousMap.const (Fan b) (b i)).Homotopy (point b) where
  toFun z := z.2.arm i z.1
  continuous_toFun := (cont_arm i).comp continuous_swap
  map_zero_left v := (v.arm i).source
  map_one_left v := (v.arm i).target

abbrev Fiber (b : ι → X) (x : X) := ∀ i, Path (b i) x

def incl (b : ι → X) (x : X) : C(Fiber b x,Fan b) :=
  ⟨Fan.mk x,cont continuous_const (fun i =>
    (Path.continuous_uncurry_iff (g := fun z : Fiber b x => z i)).mpr (continuous_apply i))⟩

def back (b : ι → X) (j : ι) : C(Fan b,Fiber b (b j)) :=
  ⟨fun u i => (u.arm i).trans (u.arm j).symm, by
    apply continuous_pi
    intro i
    apply Path.continuous_uncurry_iff.mp
    exact Path.trans_continuous_family (fun u : Fan b => u.arm i) (cont_arm i)
      (fun u => (u.arm j).symm) (Path.symm_continuous_family _ (cont_arm j))⟩

def pause (b : ι → X) : C(Fan b,Fan b) :=
  ⟨fun u => ⟨u.tip,fun i => (u.arm i).trans (.refl _)⟩,
    cont cont_tip (fun i => Path.trans_continuous_family (fun u : Fan b => u.arm i) (cont_arm i)
      (fun u => Path.refl u.tip) (cont_tip.comp continuous_fst))⟩

def unpause (b : ι → X) : (pause b).Homotopy (ContinuousMap.id _) where
  toFun u := ⟨u.2.tip,fun i =>
    (u.2.arm i).reparam (pace u.1) (pace u.1).continuous (pace u.1).source (pace u.1).target⟩
  map_zero_left p := ext rfl (fun i => pace_zero (p.arm i))
  map_one_left p := ext rfl (fun i => pace_one (p.arm i))
  continuous_toFun := by
    apply cont
    · change Continuous fun u : I × Fan b => u.2.tip
      exact cont_tip.comp continuous_snd
    intro i
    have q := pace_cont.comp (show Continuous (fun u : (I × Fan b) × I => (u.1.1,u.2))
      from by fun_prop)
    exact (cont_arm i).comp ((continuous_snd.comp continuous_fst).prodMk q)

def initial (p : Path x y) (t : I) : Path x (p t) where
  toFun s := p (min t s)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [min_eq_left (show t ≤ (1:I) from t.property.2)]

theorem cont_initial {a z : Y → X} (g : ∀ u, Path (a u) (z u))
    (hg : Continuous ↿g) : Continuous ↿(fun w : I × Y => initial (g w.2) w.1) :=
  hg.comp (show Continuous (fun u : (I × Y) × I => (u.1.2,min u.1.1 u.2)) from by fun_prop)

theorem cont_follow {a : Y → Fan b} {z : Y → X} (g : ∀ u, Path (a u).tip (z u))
    (ha : Continuous a) (hg : Continuous ↿g) :
    Continuous (fun u => (⟨z u,fun i => ((a u).arm i).trans (g u)⟩ : Fan b)) := by
  apply cont
  · have k := hg.comp (show Continuous (fun u : Y => (u,(1:I))) from by fun_prop)
    change Continuous (fun u => g u 1) at k
    simpa only [Path.target] using k
  intro i
  exact Path.trans_continuous_family (fun u : Y => (a u).arm i)
    ((cont_arm i).comp (ha.prodMap continuous_id)) g hg

def follow (u : Fan b) (p : Path u.tip y) : Fan b :=
  ⟨y,fun i => (u.arm i).trans p⟩

theorem follow_zero (u : Fan b) (p : Path u.tip y) :
    follow u (initial p 0) = pause b u := by
  apply ext p.source
  intro i t
  change ((u.arm i).trans (initial p 0)) t = ((u.arm i).trans (Path.refl u.tip)) t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · rfl
  simp [initial]

theorem follow_one (u : Fan b) (p : Path u.tip y) :
    follow u (initial p 1) = follow u p := by
  apply ext p.target
  intro i t
  change ((u.arm i).trans (initial p 1)) t = ((u.arm i).trans p) t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · rfl
  simp [initial,show ∀ s : I, min 1 s = s from fun s => min_eq_right s.property.2]

def retract (b : ι → X) (j : ι) :
    ((incl b (b j)).comp (back b j)).Homotopy (pause b) :=
  ContinuousMap.Homotopy.symm
    { toFun := fun u => follow u.2 (initial (u.2.arm j).symm u.1)
      map_zero_left := fun _ => follow_zero _ _
      map_one_left := fun _ => follow_one _ _
      continuous_toFun := cont_follow (a := fun u : I × Fan b => u.2)
        (fun u => initial (u.2.arm j).symm u.1) continuous_snd
        (cont_initial (fun u : Fan b => (u.arm j).symm)
          (Path.symm_continuous_family _ (cont_arm j))) }

theorem abelian (u : Fan b) (j : ι) : Abelian u :=
  Abelian.pull u (back b j) (Abelian.pi (fun _ => Curve.at_path _))
    (recover (retract b j) (unpause b) u)

theorem arms {u v : Fan b} (ht : u.tip = v.tip)
    (he : ∀ i, seg (u.arm i) = seg (v.arm i)) : Nonempty (Path u v) := by
  obtain ⟨u,p⟩ := u
  obtain ⟨v,q⟩ := v
  change u = v at ht
  subst v
  have h (i : ι) : Nonempty ((p i).Homotopy (q i)) := seg_eq.mp (he i)
  let F (i : ι) := (h i).some
  let G (i : ι) : Path (p i) (q i) := ⟨⟨(F i).eval,
    Path.continuous_uncurry_iff.mp (F i).continuous⟩,(F i).eval_zero,(F i).eval_one⟩
  exact ⟨(Path.pi G).map (incl b u).continuous⟩

theorem connected {u v : Fan b} (p : Path u.tip v.tip)
    (h : ∀ i, seg (u.arm i) * seg p = seg (v.arm i)) : Nonempty (Path u v) := by
  let q : Path (pause b u) (follow u p) :=
    ⟨⟨fun t => follow u (initial p t),
      cont_follow (a := fun _ : I => u) (fun t => initial p t) continuous_const
        (p.continuous.comp (show Continuous (fun z : I × I => min z.1 z.2) from by fun_prop))⟩,
      follow_zero _ _,follow_one _ _⟩
  obtain ⟨r⟩ := arms (u := follow u p) (v := v) rfl
    (fun i => (seg_trans (u.arm i) p).trans (h i))
  exact ⟨((unpause b).evalAt u).symm.trans (q.trans r)⟩

def repeatArms (b : ι → X) (k : κ → ι) : C(Fan b,Fan (b ∘ k)) :=
  ⟨fun u => ⟨u.tip,fun i => u.arm (k i)⟩, by
    apply cont
    · exact cont_tip
    intro i
    exact cont_arm (k i)⟩

theorem repeatArms_incl (b : ι → X) (k : κ → ι) (u : Fiber b x) :
    repeatArms b k (incl b x u) = incl (b ∘ k) x (fun i => u (k i)) := rfl

end Fan

end
end Circuit
end OrientedLatticeShift
