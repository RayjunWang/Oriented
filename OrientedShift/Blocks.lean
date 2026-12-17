import OrientedShift.Rotor

/-! Distributing a loop in the fiber among blocks. At the end of one
small period the action on the fiber simply permutes these blocks. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Rotor
open Leg


variable {X : Type} [TopologicalSpace X] {m : ℕ} [NeZero m]
  {b : Fin m → X} {y : X}

abbrev repeatTuple (u : Fan.Fiber b y) : Fan.Fiber (b ∘ lane) y := fun i => u (lane i)

def copy (u : Fan.Fiber b y) (P : ℕ → Prop) :
    C(Fan.Fiber b y,Fan.Fiber (b ∘ lane) y) := by
  classical
  refine ⟨fun v i => if P (row i) then v (lane i) else u (lane i),?_⟩
  apply continuous_pi
  intro i
  by_cases h : P (row i)
  · simp only [if_pos h]; exact continuous_apply _
  simp only [if_neg h]; exact continuous_const

theorem copy_self (u : Fan.Fiber b y) (P : ℕ → Prop) : copy u P u = repeatTuple u := by
  funext i; simp [copy,repeatTuple]

variable {u : Fan.Fiber b y}
def piece (P : ℕ → Prop) (c : Loop u) : Loop (repeatTuple u) :=
  Loop.send (copy u P) (copy_self u P) c

open Classical in
theorem piece_proj (P : ℕ → Prop) (c : Loop u) (i : Fin (m*m)) :
    Loop.send (proj _ i) rfl (piece P c) =
      if P (row i) then Loop.send (proj _ (lane i)) rfl c else 1 := by
  apply Loop.ext
  simp only [piece,Loop.send_val,← push_comp]
  split
  next h =>
    have e : (proj _ i).comp (copy u P) = proj _ (lane i) := by
      apply ContinuousMap.ext; intro a
      simp [copy,proj,h]
    rw [e,Loop.send_val]
  next h =>
    have e : (proj _ i).comp (copy u P) =
        ContinuousMap.const (Fan.Fiber b y) (u (lane i)) := by
      apply ContinuousMap.ext; intro a
      simp [copy,proj,h]
    rw [e,Loop.val_one]
    obtain ⟨p,hp⟩ := Loop.onto c
    rw [← hp]
    rfl

theorem piece_zero (c : Loop u) : piece (· < 0) c = 1 := by
  apply Loop.pi_ext
  intro i
  rw [piece_proj,if_neg (Nat.not_lt_zero _),map_one]
  rfl

theorem piece_succ (c : Loop u) (n : ℕ) :
    piece (· < (n+1)) c = piece (· < n) c * piece (· = n) c := by
  classical
  apply Loop.pi_ext
  intro i
  rw [map_mul,piece_proj,piece_proj,piece_proj]
  split_ifs <;> first | omega | exact (mul_one _).symm | exact (one_mul _).symm

theorem copy_full (u : Fan.Fiber b y) :
    (Fan.incl (b ∘ lane) y).comp (copy u (· < m)) =
      (Fan.repeatArms b lane).comp (Fan.incl b y) := by
  apply ContinuousMap.ext
  intro v
  change Fan.incl _ _ _ = Fan.incl _ _ (repeatTuple v)
  apply congrArg
  funext i
  simp [copy,repeatTuple,row_lt i]

variable {A : Wheel X} {x : X}

def part {b : Fin m → X} {y : X} {u : Fan.Fiber b y} (P : ℕ → Prop) (c : Loop u) :
    Loop (Fan.repeatArms b lane (Fan.incl b y u)) :=
  Loop.send (Fan.incl (b ∘ lane) y) rfl (piece P c)

theorem part_full (c : Loop u) :
    (part (· < m) c).val = push (Fan.repeatArms b lane) (push (Fan.incl b y) c.val) := by
  change push (Fan.incl (b ∘ lane) y) (push (copy u (· < m)) c.val) = _
  rw [← push_comp,copy_full,push_comp]

theorem copy_turn (h : A.Period m) (x : X) (v : Fan.Fiber (anchors A m x) y)
    {n : ℕ} (hn : n < m) :
    ((large h x).act (n*m)).comp
      ((Fan.incl _ y).comp (copy v (· = 0))) =
       (Fan.incl _ y).comp (copy v (· = n)) := by
  apply ContinuousMap.ext
  intro w
  apply Fan.ext
  · exact (h.mul n).back y
  intro i t
  change A.act (n*m) (copy v (· = 0) w (turn m (n*m) i) t) = copy v (· = n) w i t
  rw [(h.mul n).back]
  by_cases eq : row i = n
  · simp only [copy,ContinuousMap.coe_mk,if_pos ((row_turn hn i).mpr eq),if_pos eq]
    exact congrArg (fun j => w j t) (lane_back n i)
  simp only [copy,ContinuousMap.coe_mk,if_neg (mt (row_turn hn i).mp eq),if_neg eq]
  exact congrArg (fun j => v j t) (lane_back n i)

theorem part_turn (h : A.Period m) {v : Fan.Fiber (anchors A m x) y} (c : Loop v)
    {n : ℕ} (hn : n < m) :
    (large h x).move (n*m) (part (· = 0) c).val = (part (· = n) c).val := by
  let f := Fan.incl (anchors A m x ∘ lane) y
  change push ((large h x).act (n*m)) (push f (push (copy v (· = 0)) c.val)) =
    push f (push (copy v (· = n)) c.val)
  unfold f
  rw [← push_comp (copy v (· = 0)),← push_comp,copy_turn h x v hn,push_comp]

theorem parts {v : Fan.Fiber (anchors A m x) y} (c : Loop v)
    (h : A.Period m) {Q : Leg (Fan (anchors A m x ∘ lane))}
    (g : (large h x).Step (Fan.repeatArms _ lane (Fan.incl _ y v)) Q)
    (n : ℕ) (hn : n ≤ m) : g.accum m (part (· = 0) c) n = part (· < n) c := by
  have a : Abelian (Fan.repeatArms (anchors A m x) lane (Fan.incl _ y v)) :=
    Fan.abelian _ 0
  induction n with
  | zero =>
    rw [Wheel.Step.accum]
    apply Loop.ext
    change stop _ = push (Fan.incl (anchors A m x ∘ lane) y) (piece (· < 0) c).val
    rw [piece_zero,Loop.val_one,push_stop]
    rfl
  | succ n ih =>
    have e : (large h x).act (n*m) (Fan.repeatArms _ lane (Fan.incl _ y v)) =
        Fan.repeatArms _ lane (Fan.incl _ y v) := by
      rw [← repeats h x (n*m),((small_period h x).mul n).back]
    have u : g.auto (n*m) (part (· = 0) c) = part (· = n) c := by
      rw [g.auto_lap a e]
      exact Loop.ext (part_turn h c hn)
    rw [Wheel.Step.accum,ih (Nat.le_of_succ_le hn),u]
    have join := congrArg (Loop.send (Fan.incl (anchors A m x ∘ lane) y) rfl) (piece_succ c n)
    rw [map_mul] at join
    exact join.symm

theorem raised {p : Leg X} (c : A.Closes x p m) (h : A.Period m) :
    ∃ u q, (large h x).Closes u q (m*m) := by
  obtain ⟨u,a,ha⟩ := smaller_step c h
  obtain ⟨v,b,z,t,e⟩ := Fan.in_fiber ha (small_period h x) 0
  have g := t.map (repeats h x)
  have f := repeated_fixed h x (Fan.incl _ _ v)
  have comm : Abelian (Fan.repeatArms _ lane (Fan.incl _ _ v)) := Fan.abelian _ 0
  refine ⟨_,_,g.full_lap comm f (repeated_move _ _ _) (part (· = 0) z) ?_⟩
  rw [parts z h g m le_rfl]
  apply Loop.ext
  rw [part_full,Wheel.Step.lap_val,t.walk_map (repeats h x),e]

end Rotor

end
end Circuit
end OrientedLatticeShift
