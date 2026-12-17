import OrientedShift.RimCheck
import OrientedShift.Glue

/-! Following the path and its two rotates in parallel. A closed walk of
length three gives the required closed walk at every multiple of three. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Nine
open Leg


open Dial

variable {d a b c e f g i j k : ℕ} {D : Dial d}

def aligns (a b : ℕ) := all9 fun r => rot (readWord a) r == readWord b r

theorem rotation (h : aligns a b) : rot (readWord a) = readWord b :=
  funext fun i => eq_of_beq (every h i)

variable {u : Track D a} {v : Track D b} {w : Track D c}
  {x : Track D e} {y : Track D f} {z : Track D g}
  {x' : Track D i} {y' : Track D j} {z' : Track D k}

structure From (u : Track D a) (x : Track D e) (p : Leg D.Space) : Prop where
  src : p.src = D.vertex (readWord a)
  dst : p.dst = D.vertex (readWord e)
  eq : u.leg * p = x.leg

theorem From.refl (u : Track D a) : From u u (stop (D.vertex (readWord a))) :=
  ⟨rfl,rfl,stop_right u.dst⟩

variable {p q : Leg D.Space}

theorem From.add (h : From u x p) (l : From x x' q) : From u x' (p*q) := by
  have r := h.dst.trans l.src.symm
  refine ⟨(src_mul _ _).trans h.src,(dst_mul r).trans l.dst,?_⟩
  rw [← assoc (u.dst.trans h.src.symm) r,h.eq,l.eq]

theorem Fact.via (h : Fact x x') :
    From x x' (D.edge (readWord e) (readWord i)) :=
  ⟨D.edge_src h.fits,D.edge_dst h.fits,h.path⟩

theorem rotated_edge (l : aligns e f) (r : aligns i j) (h : Fact x x') :
    D.turn.move 1 (D.edge (readWord e) (readWord i)) = D.edge (readWord f) (readWord j) := by
  rw [D.edge_rot h.fits,rotation l,rotation r]

structure Trip (u : Track D a) (v : Track D b) (w : Track D c)
    (x : Track D e) (y : Track D f) (z : Track D g) : Prop where
  xy : aligns e f
  yz : aligns f g
  data : ∃ p, From u x p ∧ From v y (D.turn.move 1 p) ∧
    From w z (D.turn.move 1 (D.turn.move 1 p))

theorem beginTrip (u : Track D a) (v : Track D b) (w : Track D c)
    (h : aligns a b && aligns b c) : Trip u v w u v w := by
  obtain ⟨r,s⟩ := two h
  have l : D.turn.act 1 (D.vertex (readWord a)) = D.vertex (readWord b) :=
    (D.rotate_vertex u.valid).trans (congrArg D.vertex (rotation r))
  have k' : D.turn.act 1 (D.vertex (readWord b)) = D.vertex (readWord c) :=
    (D.rotate_vertex v.valid).trans (congrArg D.vertex (rotation s))
  refine ⟨r,s,_,From.refl u,?_,?_⟩
  · rw [Wheel.move_stop,l]; exact From.refl v
  rw [Wheel.move_stop,l,Wheel.move_stop,k']
  exact From.refl w

theorem Trip.more (t : Trip u v w x y z) (r : Fact x x') (s : Fact y y') (h : Fact z z')
    (l : aligns i j && aligns j k) : Trip u v w x' y' z' := by
  obtain ⟨p,p₀,p₁,p₂⟩ := t.data
  obtain ⟨m,n⟩ := two l
  have joint := p₀.dst.trans r.via.src.symm
  refine ⟨m,n,_,p₀.add r.via,?_,?_⟩
  · rw [Wheel.move_mul _ _ joint,rotated_edge t.xy m r]
    exact p₁.add s.via
  rw [Wheel.move_mul _ _ joint,rotated_edge t.xy m r,
    Wheel.move_mul _ _ (p₁.dst.trans s.via.src.symm),rotated_edge t.yz n s]
  exact p₂.add h.via

theorem multiple {X : Type} [TopologicalSpace X] {A : Wheel X} {x : X} {p : Leg X}
    {m n : ℕ} (h : A.Closes x p m) (e : m ∣ n) : A.Closes x p n := by
  obtain ⟨r,rfl⟩ := e
  refine ⟨h.toStep,?_⟩
  induction r with
  | zero => simp [Wheel.walk,h.src]
  | succ r ih =>
    rw [Nat.mul_succ,h.walk_add,h.loop,Wheel.move_stop,stop_right (h.walk_dst _),ih]

theorem finish (t : Trip u v w v w u) : ContinuousTo d T8 := by
  obtain ⟨p,r,s,h⟩ := t.data
  have b' : D.turn.act 1 (D.vertex (readWord a)) = D.vertex (readWord b) := by
    rw [← r.src,← Wheel.move_src,s.src]
  have st : D.turn.Step (D.vertex (readWord a)) p := ⟨r.src,r.dst.trans b'.symm⟩
  have cl : D.turn.Closes (D.vertex (readWord a)) p 3 := by
    refine ⟨st,?_⟩
    have f : From u u (D.turn.walk p 3) := by
      rw [Wheel.walk,Wheel.walk,st.walk_one,show (2:ℕ) = 1+1 from rfl,D.turn.move_add 1 1]
      exact (r.add s).add h
    apply Leg.cancel (u.dst.trans f.src.symm) (show u.leg.dst = (stop (D.vertex (readWord a))).src from u.dst)
    rw [f.eq,stop_right u.dst]
  have : NeZero D.M := ⟨D.pos.ne'⟩
  exact Survey.Atlas.transfer (multiple cl (dvd_trans (by decide : 3 ∣ 9) D.nine))

end Nine

end
end Circuit
end OrientedLatticeShift
