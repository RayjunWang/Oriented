import OrientedShift.Faces
import OrientedShift.Bridges
import OrientedShift.Check

/-! A kernel-checkable elimination procedure for a finite list of two-site
moves. It only commutes moves on disjoint edges in different slots. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Certificate
open Trace Tokens Sites Faces

abbrev Hop := ℕ × ℕ
abbrev Route := List Hop
abbrev Mark := Bool × Hop

def reverse (u : Route) := u.reverse.map Prod.swap

@[simp] theorem reverse_nil : reverse [] = [] := rfl
@[simp] theorem reverse_cons (a : Hop) (u : Route) :
    reverse (a::u) = reverse u ++ [a.swap] := by simp [reverse]

@[simp] theorem reverse_reverse (u : Route) : reverse (reverse u) = u := by
  simp [reverse,Function.comp_def]

def opposite (a b : Mark) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.2 && a.2.2 == b.2.1

def commute (a b : Mark) : Bool :=
  a.1 != b.1 && a.2.1 != b.2.1 && a.2.1 != b.2.2 && a.2.2 != b.2.1 && a.2.2 != b.2.2

def reduceHead (a : Mark) : List Mark → List Mark
  | [] => [a]
  | b::l => if opposite a b then l else
      if commute a b then b::reduceHead a l else a::b::l

def reduceMarks : List Mark → List Mark
  | [] => []
  | a::l => reduceHead a (reduceMarks l)

def mark (t : Bool) (u : Route) := u.map (Prod.mk t)

def triangleTest (u v w : Route) : Bool :=
  (reduceMarks (mark false u ++ mark false v ++ mark false (reverse w))).isEmpty

def squareTest (u v w z : Route) : Bool :=
  (reduceMarks (mark false u ++ mark true v ++ mark false (reverse z) ++
    mark true (reverse w))).isEmpty

def hexTest (u v w x y z : Route) : Bool :=
  (reduceMarks (mark false u ++ mark true v ++ mark false w ++
    mark true x ++ mark false y ++ mark true z)).isEmpty

noncomputable section

variable {E : Network ℕ} {u v w x y z : Route}

open Classical in
def single (E : Network ℕ) (a : Hop) : List (Edge E) :=
  if h : E.adj a.1 a.2 then [⟨a.1,a.2,h⟩] else []

def liftPath (E : Network ℕ) (u : Route) : List (Edge E) := u.flatMap (single E)

theorem single_rev (a : Hop) : single E a.swap = back (single E a) := by
  by_cases e : E.adj a.1 a.2
  · have f : E.adj a.swap.1 a.swap.2 := E.rev e
    rw [single,dif_pos f,single,dif_pos e]; rfl
  have f : ¬E.adj a.swap.1 a.swap.2 := fun k => e (E.rev k)
  rw [single,dif_neg f,single,dif_neg e]; rfl

@[simp] theorem lift_nil : liftPath E [] = [] := rfl

theorem lift_cons (a : Hop) (u : Route) :
    liftPath E (a::u) = single E a ++ liftPath E u := rfl

theorem lift_rev (u : Route) : liftPath E (reverse u) = back (liftPath E u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [reverse_cons,lift_cons,back_append,← ih,← single_rev]
    simp [liftPath]

theorem single_mem {e : Edge E} {a : Hop} (h : e ∈ single E a) :
    e.src = a.1 ∧ e.dst = a.2 := by
  unfold single at h
  split at h
  · rw [List.mem_singleton.mp h]; exact ⟨rfl,rfl⟩
  contradiction

def side (i j : J) (t : Bool) := if t then j else i
def letter (E : Network ℕ) (i j : J) (a : Mark) : B J E :=
  spell (side i j a.1) (single E a.2)

theorem letter_inv (E : Network ℕ) (i j : J) {a b : Mark} (h : opposite a b) :
    letter E i j b = (letter E i j a)⁻¹ := by
  have e : b = (a.1,a.2.swap) := by
    simp only [opposite,Bool.and_eq_true,beq_iff_eq] at h
    exact Prod.ext h.1.1.symm (Prod.ext h.2.symm h.1.2.symm)
  rw [e]
  simp only [letter,single_rev,spell_back]

theorem letter_comm (E : Network ℕ) {i j : J} (e : i ≠ j) {a b : Mark} (h : commute a b) :
    Commute (letter E i j a) (letter E i j b) := by
  simp only [commute,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨t,n₁⟩,n₂⟩,n₃⟩,n₄⟩ := h
  apply commute_spell
  · revert t
    cases a.1 <;> cases b.1 <;> simp [side,e,Ne.symm e]
  intro _ p hp q hq
  obtain ⟨ps,pd⟩ := single_mem hp
  obtain ⟨qs,qd⟩ := single_mem hq
  change ∀ s, p.has s → ¬q.has s
  simp only [Edge.has,ps,pd,qs,qd]
  rintro _ (rfl|rfl) (k|k) <;> contradiction

def evaluate (E : Network ℕ) (i j : J) := Trace.value (letter E i j)

theorem head_ok (E : Network ℕ) {i j : J} (e : i ≠ j) (a : Mark) (l : List Mark) :
    evaluate E i j (reduceHead a l) = letter E i j a * evaluate E i j l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold evaluate at *
    rw [reduceHead,value]
    split
    · rename_i h; rw [letter_inv E _ _ h,mul_inv_cancel_left]
    split
    · rename_i h
      rw [value,ih,← mul_assoc,← (letter_comm E e h).eq,mul_assoc]
    rfl

theorem marks_ok (E : Network ℕ) {i j : J} (e : i ≠ j) (l : List Mark)
    (h : (reduceMarks l).isEmpty) : evaluate E i j l = 1 := by
  have k (w : List Mark) : evaluate E i j (reduceMarks w) = evaluate E i j w := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [reduceMarks,head_ok _ e,ih]; rfl
  rw [← k,List.isEmpty_iff.mp h]; rfl

theorem eval_append (i j : J) (l m : List Mark) :
    evaluate E i j (l++m) = evaluate E i j l * evaluate E i j m := value_append _ _ _

theorem eval_mark (i j : J) (t : Bool) (u : Route) :
    evaluate E i j (mark t u) = spell (side i j t) (liftPath E u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change letter _ _ _ (t,a) * evaluate _ _ _ (mark t u) = _
    rw [ih,lift_cons,spell_append]
    rfl

theorem triangle_ok (E : Network ℕ) (h : triangleTest u v w) (s : J) :
    spell s (liftPath E u) * spell s (liftPath E v) = spell s (liftPath E w) := by
  unfold triangleTest at h
  have l := marks_ok E (show s ≠ s+1 by simp) _ h
  simp only [eval_append,eval_mark,side,Bool.false_eq_true,if_false,lift_rev,spell_back] at l
  exact mul_inv_eq_one.mp l

theorem square_ok (E : Network ℕ) (h : squareTest u v w z) :
    spell (0 : J) (liftPath E u) * spell 1 (liftPath E v) =
      spell 1 (liftPath E w) * spell 0 (liftPath E z) := by
  unfold squareTest at h
  have l := marks_ok E (show (0 : J) ≠ 1 by decide) _ h
  simp only [eval_append,eval_mark,side,Bool.false_eq_true,if_false,if_true,lift_rev,spell_back] at l
  apply mul_inv_eq_one.mp
  rw [mul_inv_rev,← mul_assoc]
  exact l

theorem hex_ok (E : Network ℕ) (h : hexTest u v w x y z) :
    Cube (liftPath E u) (liftPath E v) (liftPath E w) (liftPath E x)
      (liftPath E y) (liftPath E z) := by
  unfold hexTest at h
  have l := marks_ok E (show (0 : J) ≠ 1 by decide) _ h
  simpa only [Cube,eval_append,eval_mark,side,Bool.false_eq_true,if_false,if_true] using l

end

end Certificate
end OrientedLatticeShift
