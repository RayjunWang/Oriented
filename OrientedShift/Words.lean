import OrientedShift.Dial
import OrientedShift.Ceiling

/-! The periodic vertices and their canonical edges. Word position increases
under every positive generator. A shift of the phase rotates words to the right. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg


open Room

abbrev Word := Fin 9 → Fin 8
abbrev Slots := Fin 9 → Set (Fin 8)

def pos9 (t : ℤ) : Fin 9 := ⟨residue 9 (-t),residue_lt (by decide) _⟩

theorem pos9_eq {s t : ℤ} (e : s ≡ t [ZMOD 9]) : pos9 s = pos9 t := by
  apply Fin.ext
  exact congrArg Int.toNat e.neg

theorem pos9_more (t : ℤ) {u : ℤ} {a : Fin 9} (e : -u ≡ (a.val : ℤ) [ZMOD 9]) :
    pos9 (t+u) = pos9 t + a := by
  apply Fin.ext
  have h : residue 9 (-u) = a.val := by
    have l := congrArg Int.toNat e
    change (-u % 9).toNat = ((a.val : ℤ) % 9).toNat at l
    change (-u % 9).toNat = _
    omega
  change residue 9 (-(t+u)) = (residue 9 (-t) + a.val) % 9
  rw [← h,residue_add (by decide),neg_add]

theorem pos9_rot (t : ℤ) : pos9 (t+1) = pos9 t + 8 := pos9_more t (by decide)

def rot (a : Word) : Word := fun k => a (k+8)

def Cross (a b : Word) := ∀ k, T8 (a k) (b (k+1))
abbrev Valid (a : Word) := Cross a a

structure Fits (a b : Word) : Prop where
  left : Valid a
  right : Valid b
  forw : Cross a b
  back : Cross b a

theorem Fits.swap {a b : Word} (e : Fits a b) : Fits b a :=
  ⟨e.right,e.left,e.back,e.forw⟩

theorem Cross.rotated {a b : Word} (e : Cross a b) : Cross (rot a) (rot b) := by
  intro k
  unfold rot
  rw [add_right_comm k 1 8]
  exact e _

theorem Fits.rotated {a b : Word} (e : Fits a b) : Fits (rot a) (rot b) :=
  ⟨e.left.rotated,e.right.rotated,e.forw.rotated,e.back.rotated⟩

def Clear (S : Slots) := ∀ k a b, a ∈ S k → b ∈ S (k+1) → T8 a b

variable {d : ℕ} (D : Dial d) {a b c : Word}

abbrev Space := Room D.χ D.M
abbrev turn := clock D.χ D.M

theorem pos9_period (t : ℤ) : pos9 (t+D.M) = pos9 t := by
  apply pos9_eq
  have h : (9:ℤ) ∣ D.M := by exact_mod_cast D.nine
  simpa only [add_zero] using (Int.ModEq.refl t).add (Int.modEq_zero_iff_dvd.mpr h)

theorem pos9_step (t : ℤ) (i : Fin d) : pos9 (t+D.χ (basis i)) = pos9 t + 1 := by
  apply pos9_more
  exact (D.layer i).neg.trans (by decide)

def envelope (S : Slots) (e : Clear S) (n : ∀ k, (S k).Nonempty) : D.Space where
  opts t := S (pos9 t)
  per t := by rw [D.pos9_period]
  possible := by
    choose f hf using n
    refine ⟨fun t => f (pos9 t),fun t => hf _,?_⟩
    intro t i
    simp only [D.pos9_step]
    exact e _ _ _ (hf _) (hf _)
  safe := safe_clear (by
    intro t i a b ha hb
    rw [D.pos9_step] at hb
    exact e _ _ _ ha hb)

def point {a : Word} (h : Valid a) : D.Space where
  opts t := {a (pos9 t)}
  per t := by rw [D.pos9_period]
  possible := ⟨fun t => a (pos9 t),fun _ => rfl,fun t i => by
    simp only [D.pos9_step]; exact h _⟩
  safe := safe_clear (by
    intro t i u v hu hv
    rw [D.pos9_step] at hv
    rw [show u = _ from hu,show v = _ from hv]
    exact h _)

def basic : Word := ![0,1,2,0,1,2,0,1,2]

theorem basic_ok : Valid basic := by unfold Valid Cross T8; decide

open Classical in
def vertex (a : Word) : D.Space := if h : Valid a then D.point h else D.point basic_ok

theorem on_word (h : Valid a) (t : ℤ) : (D.vertex a).opts t = {a (pos9 t)} := by
  rw [vertex,dif_pos h]
  rfl

theorem subsumed (h : Valid a) {u : D.Space} (e : ∀ t, a (pos9 t) ∈ u.opts t) :
    D.vertex a ≤ u := by
  intro t
  rw [D.on_word h]
  exact Set.singleton_subset_iff.mpr (e t)

theorem rotate_vertex (h : Valid a) : slide 1 (D.vertex a) = D.vertex (rot a) := by
  apply Room.ext; intro t
  change (D.vertex a).opts (t+↑(1:ℕ)) = _
  rw [D.on_word h,D.on_word h.rotated,Nat.cast_one,pos9_rot]
  rfl

theorem common (p : Fits a b) (q : Fits b c) (r : Fits a c) :
    ∃ u : D.Space, D.vertex a ≤ u ∧ D.vertex b ≤ u ∧ D.vertex c ≤ u := by
  let S : Slots := fun k => {a k,b k,c k}
  have e : Clear S := by
    intro k x y hx hy
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    · exact p.left _
    · exact p.forw _
    · exact r.forw _
    · exact p.back _
    · exact p.right _
    · exact q.forw _
    · exact r.back _
    · exact q.back _
    · exact r.right _
  let u := D.envelope S e (fun k => ⟨_,Or.inl rfl⟩)
  exact ⟨u,D.subsumed p.left (fun t => Or.inl rfl),
    D.subsumed p.right (fun t => Or.inr (Or.inl rfl)),
    D.subsumed q.right (fun t => Or.inr (Or.inr rfl))⟩

def edge (a b : Word) := jump (D.vertex a) (D.vertex b)

theorem shared (p : Fits a b) : Shared (D.vertex a) (D.vertex b) := by
  obtain ⟨u,h,k,_⟩ := D.common p p.swap ⟨p.left,p.left,p.left,p.left⟩
  exact ⟨u,h,k⟩

theorem edge_src (p : Fits a b) : (D.edge a b).src = D.vertex a := (jumps (D.shared p)).1

theorem edge_dst (p : Fits a b) : (D.edge a b).dst = D.vertex b := (jumps (D.shared p)).2

theorem edge_rev (p : Fits a b) : D.edge b a = (D.edge a b)⁻¹ := Room.flip (D.shared p)

theorem edge_rot (p : Fits a b) : D.turn.move 1 (D.edge a b) = D.edge (rot a) (rot b) := by
  rw [edge,edge,turn,move_jump 1 (D.shared p),D.rotate_vertex p.left,D.rotate_vertex p.right]

theorem triangle (p : Fits a b) (q : Fits b c) (r : Fits a c) :
    D.edge a b * D.edge b c = D.edge a c := by
  obtain ⟨_,e,f,g⟩ := D.common p q r
  exact Room.along e f g

end Dial

end
end Circuit
end OrientedLatticeShift
