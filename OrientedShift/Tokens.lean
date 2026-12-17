import OrientedShift.Commutation
import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-! A reversible motion model for three distinguishable tokens on a graph.
A word records the edge used, but does not name the token that moves. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Tokens

open Trace

noncomputable section

structure Network (V : Type) where
  adj : V → V → Prop
  rev : ∀ {a b}, adj a b → adj b a
  ne : ∀ {a b}, adj a b → a ≠ b

variable {V : Type} {E : Network V}

@[ext] structure Edge {V : Type} (E : Network V) where
  src : V
  dst : V
  link : E.adj src dst

def Edge.has (a : Edge E) (v : V) := v = a.src ∨ v = a.dst
def Edge.flip (a : Edge E) : Edge E := ⟨a.dst,a.src,E.rev a.link⟩

variable {a b : Edge E} {s : V}

theorem Edge.ne (a : Edge E) : a.src ≠ a.dst := E.ne a.link
theorem Edge.left (a : Edge E) : a.has a.src := .inl rfl
theorem Edge.right (a : Edge E) : a.has a.dst := .inr rfl

instance : Alphabet (Edge E) where
  bar := Edge.flip
  inv_inv _ := rfl
  ne a e := a.ne (congrArg Edge.dst e)
  independent a b := ∀ v, a.has v → ¬b.has v
  irrefl a h := h a.src a.left a.left
  symm h v e f := h v f e
  inv := by intros; simp [Edge.flip,Edge.has,or_comm]

@[simp] theorem bar_src (a : Edge E) : (bar a).src = a.dst := rfl
@[simp] theorem bar_dst (a : Edge E) : (bar a).dst = a.src := rfl
@[simp] theorem bar_has (a : Edge E) (v : V) : (bar a).has v ↔ a.has v := or_comm

theorem sep (h : independent a b) (e : a.has s) (f : b.has s) : False := h s e f

abbrev Frame (V : Type) := Fin 3 ↪ V

def prev (i : Fin 3) : Fin 3 := if i = 0 then 2 else if i = 1 then 0 else 1

theorem prev_inj : Function.Injective prev :=
  show ∀ i j, prev i = prev j → i = j by decide

theorem prev_ne (i : Fin 3) : prev i ≠ i := by fin_cases i <;> decide

theorem prev_three (i : Fin 3) : prev (prev (prev i)) = i := by fin_cases i <;> decide

def turn (x : Frame V) : Frame V := ⟨fun i => x (prev i),x.injective.comp prev_inj⟩

@[simp] theorem turn_apply (x : Frame V) (i : Fin 3) : turn x i = x (prev i) := rfl

variable {x y z : Frame V} {i j : Fin 3}

def Step (a : Edge E) (x y : Frame V) : Prop :=
  ∃ i, x i = a.src ∧ y i = a.dst ∧ ∀ j, j ≠ i → y j = x j

theorem Step.rev (h : Step a x y) : Step (bar a) y x := by
  obtain ⟨i,p,q,r⟩ := h
  exact ⟨i,q,p,fun t e => (r t e).symm⟩

theorem Step.det (h : Step a x y) (k : Step a x z) : y = z := by
  obtain ⟨i,p,q,r⟩ := h
  obtain ⟨j,l,m,n⟩ := k
  have e := x.injective (p.trans l.symm)
  subst j
  ext t
  by_cases ht : t = i
  · subst t; exact q.trans m.symm
  exact (r t ht).trans (n t ht).symm

theorem Step.vacant (h : Step a x y) (i : Fin 3) : x i ≠ a.dst := by
  obtain ⟨j,p,q,r⟩ := h
  intro e
  by_cases l : i = j
  · subst j; exact a.ne (p.symm.trans e)
  exact l (y.injective ((r i l).trans (e.trans q.symm)))

theorem Step.rotate (h : Step a x y) : Step a (turn x) (turn y) := by
  obtain ⟨i,p,q,r⟩ := h
  refine ⟨prev (prev i),by simp [prev_three,p],by simp [prev_three,q],?_⟩
  intro j e
  exact r _ (fun k => e (prev_inj (k.trans (prev_three _).symm)))

theorem step_square (e : independent a b) (h : Step a x y) (k : Step b y z) :
    ∃ t, Step b x t ∧ Step a t z := by
  have hv := k.vacant
  obtain ⟨i,p,q,r⟩ := h
  obtain ⟨j,l,m,n⟩ := k
  have hij : i ≠ j := by
    rintro rfl
    exact sep e a.right (.inl (q.symm.trans l))
  have vb (d : Fin 3) : x d ≠ b.dst := by
    by_cases hd : d = i
    · subst d
      rw [p]
      exact fun h => sep e a.left (.inr h)
    rw [← r d hd]; exact hv d
  let t : Frame V := ⟨fun d => if d = j then b.dst else x d,by
    intro d f
    dsimp
    split_ifs with hd hf hf
    · exact fun _ => hd.trans hf.symm
    · exact fun h => (vb f h.symm).elim
    · exact fun h => (vb d h).elim
    exact fun h => x.injective h⟩
  have et (d : Fin 3) : t d = if d = j then b.dst else x d := rfl
  refine ⟨t,⟨j,(r j hij.symm).symm.trans l,by simp [et],?_⟩,
    i,by simp [et,hij,p],(n i hij).trans q,?_⟩
  · intro d hd; simp [et,hd]
  intro d hd
  by_cases hf : d = j
  · subst d; simp [et,m]
  simp [et,hf,n d hf,r d hd]

def tokens (E : Network V) : Motion (Edge E) (Frame V) where
  step := Step
  rev := Step.rev
  det := Step.det
  square := step_square

variable {u v : List (Edge E)} {g h : G (Edge E)}

theorem rotate_run (p : Run (tokens E) u x y) : Run (tokens E) u (turn x) (turn y) := by
  induction u generalizing x with
  | nil => exact congrArg turn (run_nil.mp p)
  | cons a u ih =>
    obtain ⟨s,h,k⟩ := run_cons.mp p
    exact run_cons.mpr ⟨turn s,Step.rotate h,ih k⟩

theorem rotate_legal (p : Legal (tokens E) g x y) :
    Legal (tokens E) g (turn x) (turn y) := rotate_run p

theorem turn_pow (p : Legal (tokens E) g x (turn x)) (n : ℕ) :
    ∃ y, Legal (tokens E) (g^n) x y := by
  induction n with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    obtain ⟨s,e⟩ := ih
    exact ⟨turn s,by rw [pow_succ']; exact p.mul (rotate_legal e)⟩

theorem run_const (p : Run (tokens E) u x y) {P : V → Prop}
    (he : ∀ a ∈ u, P a.src ↔ P a.dst) (i : Fin 3) : P (x i) ↔ P (y i) := by
  induction u generalizing x with
  | nil => rw [run_nil.mp p]
  | cons a u ih =>
    obtain ⟨s,k,q⟩ := run_cons.mp p
    have e := ih q (fun a ha => he a (List.mem_cons_of_mem _ ha))
    rw [← e]
    obtain ⟨j,l,m,n⟩ := (show Step _ _ _ from k)
    by_cases h : i = j
    · subst i; rw [l,m]; exact he _ (by simp)
    rw [n _ h]

theorem run_uses (p : Run (tokens E) u x y) {P : V → Prop}
    (hi : ∀ i, P (x i)) (he : ∀ a ∈ u, P a.src → P a.dst) :
    ∀ a ∈ u, P a.src := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
    obtain ⟨s,k,q⟩ := run_cons.mp p
    obtain ⟨j,l,m,n⟩ := (show Step _ _ _ from k)
    have h : P a.src := l ▸ hi j
    have hs (i : Fin 3) : P (s i) := by
      by_cases e : i = j
      · subst i; rw [m]; exact he _ (by simp) h
      rw [n i e]; exact hi i
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h'
    · exact h
    exact ih q hs (fun b e => he _ (List.mem_cons_of_mem _ e)) b h'

theorem run_fixed (p : Run (tokens E) u x y) (i : Fin 3)
    (avoid : ∀ a ∈ u, x i ≠ a.src) : x i = y i := by
  induction u generalizing x with
  | nil => rw [run_nil.mp p]
  | cons a u ih =>
    obtain ⟨s,k,q⟩ := run_cons.mp p
    obtain ⟨j,l,_,n⟩ := (show Step _ _ _ from k)
    have e : i ≠ j := by rintro rfl; exact avoid a (by simp) l
    rw [← n i e]
    exact ih q (fun b hb => by rw [n i e]; exact avoid _ (List.mem_cons_of_mem _ hb))

theorem covers (p : Run (tokens E) u x (turn x)) (i : Fin 3) :
    ∃ a ∈ u, x i = a.src := by
  by_contra h
  have k : x i = x (prev i) := run_fixed p i (fun a ha he => h ⟨a,ha,he⟩)
  exact prev_ne i (x.injective k.symm)

theorem turn_transitive {P : Fin 3 → Prop} (h : ∀ i, P i ↔ P (prev i))
    (i j : Fin 3) : P i ↔ P j := by
  have h₁ : P 1 ↔ P 0 := h 1
  have h₂ : P 2 ↔ P 1 := h 2
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] <;> tauto

theorem linked (p : Run (tokens E) u x (turn x)) : Linked u := by
  intro P hp a ha h
  let Q (s : V) := ∃ b ∈ u, b.has s ∧ P b
  have edge (b : Edge E) (hb : b ∈ u) {s : V} (hs : b.has s) : Q s ↔ P b := by
    constructor
    · rintro ⟨c,hc,l,k⟩
      exact hp c hc b hb (fun e => sep e l hs) k
    exact fun e => ⟨b,hb,hs,e⟩
  have eq (b : Edge E) (hb : b ∈ u) : Q b.src ↔ Q b.dst :=
    (edge b hb b.left).trans (edge b hb b.right).symm
  have init (i : Fin 3) : Q (x i) := by
    by_contra hn
    have hi (j : Fin 3) : ¬ Q (x j) :=
      mt (turn_transitive (P := fun k => Q (x k)) (run_const p eq) j i).mp hn
    have hm := run_uses p (P := fun s => ¬ Q s) hi (fun b hb => mt (eq b hb).mpr)
    exact hm a ha ((edge a ha a.left).mpr h)
  intro b hb
  exact (edge b hb b.left).mp (run_uses p init (fun c hc => (eq c hc).mp) b hb)

theorem dependent_only (p : Run (tokens E) u x (turn x))
    (q : Run (tokens E) v x y) (h : TraceComm u v) : ∀ a ∈ v, a ∈ u := by
  let P (s : V) := ∃ b ∈ u, b.has s
  have hi (i : Fin 3) : P (x i) := by
    obtain ⟨b,hb,e⟩ := covers p i
    exact ⟨b,hb,.inl e⟩
  have cl (a : Edge E) (ha : a ∈ v) (he : P a.src) : a ∈ u := by
    obtain ⟨b,hb,e⟩ := he
    exact h.restrict hb ha (fun l => sep l e a.left)
  intro a ha
  exact cl a ha (run_uses q hi (fun b hb l => ⟨b,cl b hb l,b.right⟩) a ha)

/-- The short loop to be extracted from the continuous coloring. -/
def Short (E : Network V) (D : ℕ) :=
  ∃ (x : Frame V) (u : List (Edge E)), Run (tokens E) u x (turn x) ∧ u.length ≤ D

/-- It is enough to control the lengths on an arithmetic progression. -/
def Bound (g : G (Edge E)) (D : ℕ) :=
  ∃ N c : ℕ, 0 < N ∧ ∀ n : ℕ, len (g^(N*n)) ≤ c + (2*D*N)*n

theorem get_speed {D : ℕ} (no : ¬Short E D) (q : Legal (tokens E) g x (turn x))
    (bound : Bound g D) : ∃ s, Speed g s ∧ D < s ∧ s ≤ 2*D := by
  obtain ⟨z,y,u,hy,hu,he⟩ := q.cyclic_reduction
  have hs := hu.speed he
  refine ⟨u.length,hs,?_,?_⟩
  · have p : Legal (tokens E) (word u) y (turn y) := by
      rw [he]; exact (hy.inv.mul q).mul (rotate_legal hy)
    exact Nat.lt_of_not_ge (fun hl => no ⟨y,u,p.run rfl hu.red,hl⟩)
  obtain ⟨N,c,hN,hc⟩ := bound
  apply (Nat.mul_le_mul_right_iff hN).mp
  exact (hs.pow N).upper (c := c) (fun n => by rw [← pow_mul]; exact hc n)

theorem turn_ne (x : Frame V) : x ≠ turn x := by
  intro e
  have h : x 0 = x (prev 0) := congrArg (fun z : Frame V => z 0) e
  exact prev_ne _ (x.injective h.symm)

theorem turn_nonempty (p : Run (tokens E) u x (turn x)) : 0 < u.length :=
  List.length_pos_iff.mpr (by rintro rfl; exact turn_ne _ (run_nil.mp p))

theorem commute_turns (p : Run (tokens E) u x (turn x)) (hu : Cyclic u)
    (q : Legal (tokens E) g x (turn x)) (c : Commute (word u) g) :
    ∃ m k n : ℕ, 0 < n ∧ word u ^ m = (g * word u ^ k)^n := by
  obtain ⟨k,v,e,r,_,h⟩ := hu.promote c
  obtain ⟨s,hs⟩ := turn_pow p.legal k
  have hv := (q.mul (rotate_legal hs)).run e r
  obtain ⟨m,n,hn,he⟩ := h.commensurate (linked p) (dependent_only p hv h) (turn_nonempty p)
  rw [e] at he
  exact ⟨m,k,n,hn,he⟩

theorem conjugate_comm {K : Type} [Group K] {g h : K} (c : Commute g h) (z : K) :
    Commute (z⁻¹*g*z) (z⁻¹*h*z) := by
  show _ * _ = _ * _
  simp only [mul_assoc,mul_inv_cancel_left]
  rw [← mul_assoc g h,c.eq,mul_assoc]

/-- Three commuting legal motions of a triple with product one and
speed at most twice the cutoff force a short cyclic permutation. -/
theorem short_of_three {D : ℕ} {k : G (Edge E)}
    (p : Legal (tokens E) g x (turn x)) (q : Legal (tokens E) h x (turn x))
    (r : Legal (tokens E) k x (turn x)) (c : Commute g h) (he : g*h*k = 1)
    (bg : Bound g D) (bh : Bound h D) (bk : Bound k D) : Short E D := by
  by_contra no
  obtain ⟨s,hs,bs⟩ := get_speed no p bg
  obtain ⟨t,ht,bt⟩ := get_speed no q bh
  obtain ⟨l,hl,bl⟩ := get_speed no r bk
  have hz : Speed (g*h) l := by rw [← inv_eq_of_mul_eq_one_left he]; exact hl.inv
  obtain ⟨z,y,u,hy,hu,eu⟩ := p.cyclic_reduction
  have ep : Legal (tokens E) (word u) y (turn y) := by
    rw [eu]; exact (hy.inv.mul p).mul (rotate_legal hy)
  have eq := (hy.inv.mul q).mul (rotate_legal hy)
  have ec := conjugate_comm c z
  rw [← eu] at ec
  obtain ⟨m,j,n,hn,em⟩ := commute_turns (ep.run rfl hu.red) hu eq ec
  rw [eu] at ec em
  have sz : Speed (z⁻¹*g*z * (z⁻¹*h*z)) l := by
    simpa only [mul_assoc,mul_inv_cancel_left] using hz.conj z
  exact speed_contradiction (hs.conj z) (ht.conj z) sz ec hn em bs bt bl

theorem no_two : ¬ Short E 2 := by
  rintro ⟨x,u,h,e⟩
  obtain ⟨a,ha,ea⟩ := covers h 0
  obtain ⟨b,hb,eb⟩ := covers h 1
  obtain ⟨c,hc,ec⟩ := covers h 2
  have ab : a ≠ b := by
    rintro rfl; exact (by decide : (0 : Fin 3) ≠ 1) (x.injective (ea.trans eb.symm))
  have ac : a ≠ c := by
    rintro rfl; exact (by decide : (0 : Fin 3) ≠ 2) (x.injective (ea.trans ec.symm))
  have bc : b ≠ c := by
    rintro rfl; exact (by decide : (1 : Fin 3) ≠ 2) (x.injective (eb.trans ec.symm))
  cases u with
  | nil => contradiction
  | cons l u =>
    cases u with
    | nil => simp at ha hb; exact ab (ha.trans hb.symm)
    | cons m u =>
      have hu : u = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at e; omega)
      subst u
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hc
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
        contradiction

end

end Tokens
end OrientedLatticeShift
