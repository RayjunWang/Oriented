import Mathlib.Data.List.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto

/-! Signed words with a specified symmetric independence relation.
The first equivalence below only interchanges adjacent independent letters.
Cancellation is introduced separately. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Trace

class Alphabet (L : Type) where
  bar : L → L
  inv_inv : ∀ a, bar (bar a) = a
  ne : ∀ a, bar a ≠ a
  independent : L → L → Prop
  irrefl : ∀ a, ¬independent a a
  symm : ∀ {a b}, independent a b → independent b a
  inv : ∀ {a b}, independent (bar a) b ↔ independent a b

export Alphabet (bar independent)
attribute [simp] Alphabet.inv_inv

variable {L : Type} [Alphabet L] {a b : L} {u v w : List L}

theorem independent_swap : independent a b ↔ independent b a :=
  ⟨Alphabet.symm, Alphabet.symm⟩

@[simp] theorem ind_bar : independent (bar a) b ↔ independent a b := Alphabet.inv

@[simp] theorem ind_bar' : independent a (bar b) ↔ independent a b := by
  rw [independent_swap,ind_bar,independent_swap]

theorem ind_ne (h : independent a b) : a ≠ b := by
  rintro rfl
  exact Alphabet.irrefl _ h

def Clear (a : L) (u : List L) : Prop := ∀ b ∈ u, independent a b

@[simp] theorem clear_nil : Clear a [] := by simp [Clear]
@[simp] theorem clear_cons : Clear a (b::u) ↔ independent a b ∧ Clear a u := by
  simp [Clear]
@[simp] theorem clear_append : Clear a (u++v) ↔ Clear a u ∧ Clear a v := by
  simp [Clear,or_imp,forall_and]
@[simp] theorem clear_bar : Clear (bar a) u ↔ Clear a u := by simp [Clear]

inductive Shuffle : List L → List L → Prop
  | nil : Shuffle [] []
  | cons (a : L) {u v : List L} (h : Shuffle u v) : Shuffle (a::u) (a::v)
  | swap {a b : L} (h : independent a b) (u : List L) : Shuffle (a::b::u) (b::a::u)
  | trans {u v w : List L} (h : Shuffle u v) (l : Shuffle v w) : Shuffle u w

namespace Shuffle

@[refl] theorem refl (u : List L) : Shuffle u u := by
  induction u with
  | nil => exact nil
  | cons a _ ih => exact cons a ih

@[symm] theorem symm (h : Shuffle u v) : Shuffle v u := by
  induction h with
  | nil => exact nil
  | cons x _ ih => exact cons x ih
  | swap e w => exact swap (Alphabet.symm e) w
  | trans _ _ h k => exact k.trans h

theorem perm (h : Shuffle u v) : u.Perm v := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap _ w => exact .swap _ _ w
  | trans _ _ h k => exact h.trans k

theorem len (h : Shuffle u v) : u.length = v.length := h.perm.length_eq

theorem clear (h : Shuffle u v) : Clear a u ↔ Clear a v := by
  simp only [Clear,h.perm.mem_iff]

theorem left (p : List L) (h : Shuffle u v) : Shuffle (p++u) (p++v) := by
  induction p with
  | nil => exact h
  | cons x _ ih => exact cons x ih

theorem right (h : Shuffle u v) (p : List L) : Shuffle (u++p) (v++p) := by
  induction h with
  | nil => exact refl p
  | cons x _ ih => exact cons x ih
  | swap e w => exact swap e (w++p)
  | trans _ _ h k => exact h.trans k

theorem append (h : Shuffle u v) {x y : List L} (l : Shuffle x y) : Shuffle (u++x) (v++y) :=
  (h.right x).trans (l.left v)

theorem slide (h : Clear a u) (v : List L) : Shuffle (u++a::v) (a::(u++v)) := by
  induction u with
  | nil => exact refl _
  | cons x u ih =>
    obtain ⟨e,f⟩ := clear_cons.mp h
    exact (cons x (ih f)).trans (swap (Alphabet.symm e) _)

end Shuffle

/-- Keep only a dependent alphabet. Such projections are unchanged by shuffles. -/
def Test (P : L → Prop) : Prop := ∀ a b, P a → P b → ¬independent a b

open Classical in
noncomputable def read (P : L → Prop) (u : List L) : List L :=
  u.filter fun a => decide (P a)

section
omit [Alphabet L]
@[simp] theorem read_nil (P : L → Prop) : read P [] = [] := rfl

open Classical in
theorem read_cons (P : L → Prop) (a : L) (u : List L) :
    read P (a::u) = if P a then a::read P u else read P u := by
  classical
  by_cases h : P a <;> simp [read,h]

@[simp] theorem read_append (P : L → Prop) (u v : List L) :
    read P (u++v) = read P u ++ read P v := by simp [read]

@[simp] theorem read_mem {P : L → Prop} : a ∈ read P u ↔ a ∈ u ∧ P a := by simp [read]

end

theorem Shuffle.read_eq (h : Shuffle u v) {P : L → Prop} (hp : Test P) :
    read P u = read P v := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [read_cons,ih]
  | @swap a b e w =>
    by_cases ha : P a
    · have hb : ¬P b := fun hb => hp a b ha hb e
      simp [read_cons,ha,hb]
    simp [read_cons,ha]
  | trans _ _ h k => exact h.trans k

def Agree (u v : List L) : Prop := ∀ P, Test P → read P u = read P v

theorem pair_test (h : ¬ independent a b) : Test (fun x => x = a ∨ x = b) := by
  rintro _ _ (rfl|rfl) (rfl|rfl)
  · exact Alphabet.irrefl _
  · exact h
  · exact fun e => h (Alphabet.symm e)
  · exact Alphabet.irrefl _

theorem Agree.cons_cancel (h : Agree (a::u) (a::v)) : Agree u v := by
  intro P hp
  have e := h P hp
  by_cases ha : P a <;> simpa [read_cons,ha] using e

/-- A letter may be moved to the front exactly when every projection testing
that letter begins there. -/
def First (a : L) (u : List L) : Prop :=
  ∀ P, Test P → P a → ∃ z, read P u = a::z

theorem first_cons_self (a : L) (u : List L) : First a (a::u) := by
  intro P _ h
  exact ⟨read P u,by simp [read_cons,h]⟩

theorem first_nil (a : L) : ¬First a [] := by
  intro h
  obtain ⟨w,e⟩ := h _ (pair_test (Alphabet.irrefl a)) (Or.inl rfl)
  contradiction

theorem first_cons : First a (b::u) ↔ b = a ∨ independent a b ∧ First a u := by
  constructor
  · intro h
    by_cases e : independent a b
    · right
      refine ⟨e,?_⟩
      intro P hp ha
      have hb : ¬ P b := fun hb => hp _ _ ha hb e
      simpa [read_cons,hb] using h P hp ha
    left
    obtain ⟨w,l⟩ := h _ (pair_test e) (Or.inl rfl)
    simp [read_cons] at l
    exact l.1
  · rintro (rfl|⟨e,h⟩)
    · exact first_cons_self _ _
    intro P hp ha
    have hb : ¬ P b := fun hb => hp _ _ ha hb e
    simpa [read_cons,hb] using h P hp ha

theorem first_append : First a (u++v) ↔ First a u ∨ Clear a u ∧ First a v := by
  induction u with
  | nil => simp [first_nil]
  | cons x u ih =>
    simp only [List.cons_append,first_cons,ih,clear_cons]
    tauto

theorem First.expose (h : First a u) : ∃ v, Shuffle u (a::v) := by
  induction u with
  | nil => exact (first_nil _ h).elim
  | cons b u ih =>
    rcases first_cons.mp h with rfl|⟨he,h⟩
    · exact ⟨_,.refl _⟩
    obtain ⟨v,hv⟩ := ih h
    exact ⟨b::v,(hv.cons b).trans (.swap (Alphabet.symm he) _)⟩

theorem Agree.first (h : Agree u v) (a : L) : First a u ↔ First a v := by
  unfold First
  constructor <;> intro l P hp ha
  · rw [← h P hp]; exact l P hp ha
  · rw [h P hp]; exact l P hp ha

theorem Shuffle.agree (h : Shuffle u v) : Agree u v := fun _ hp => h.read_eq hp

theorem Shuffle.first (h : Shuffle u v) (a : L) : First a u ↔ First a v := h.agree.first a

theorem Agree.shuffle (h : Agree u v) : Shuffle u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact .nil
    | cons b v => exact (first_nil b ((h.first b).mpr (first_cons_self _ _))).elim
  | cons a u ih =>
    obtain ⟨w,e⟩ := ((h.first a).mp (first_cons_self _ _)).expose
    have hh : Agree (a::u) (a::w) := fun _ hp => (h _ hp).trans (e.read_eq hp)
    exact ((ih hh.cons_cancel).cons a).trans e.symm

theorem Shuffle.cons_cancel (h : Shuffle (a::u) (a::v)) : Shuffle u v :=
  h.agree.cons_cancel.shuffle

theorem Shuffle.left_cancel {p : List L} (h : Shuffle (p++u) (p++v)) : Shuffle u v := by
  apply Agree.shuffle
  intro P hp
  have e := h.read_eq hp
  simp only [read_append] at e
  exact List.append_cancel_left e

theorem Shuffle.right_cancel {p : List L} (h : Shuffle (u++p) (v++p)) : Shuffle u v := by
  apply Agree.shuffle
  intro P hp
  have e := h.read_eq hp
  simp only [read_append] at e
  exact List.append_cancel_right e

theorem First.mem (h : First a u) : a ∈ u := by
  obtain ⟨p,hp⟩ := h.expose
  exact hp.perm.mem_iff.mpr (by simp)

theorem First.compare (h : First a u) (k : First b u) : a = b ∨ independent a b := by
  obtain ⟨w,e⟩ := h.expose
  rcases first_cons.mp ((e.first _).mp k) with l|⟨l,_⟩
  · exact Or.inl l
  · exact Or.inr (Alphabet.symm l)

theorem Shuffle.reverse (h : Shuffle u v) : Shuffle u.reverse v.reverse := by
  apply Agree.shuffle
  intro P hp
  have e := congrArg List.reverse (h.read_eq hp)
  simpa [read,List.filter_reverse] using e

def Last (a : L) (u : List L) : Prop := First a u.reverse

theorem Last.mem (h : Last a u) : a ∈ u := List.mem_reverse.mp (First.mem h)

theorem Last.expose (h : Last a u) : ∃ v, Shuffle u (v++[a]) := by
  obtain ⟨v,e⟩ := First.expose h
  exact ⟨v.reverse,by simpa using e.reverse⟩

theorem Shuffle.last (h : Shuffle u v) (a : L) : Last a u ↔ Last a v :=
  h.reverse.first _

theorem last_append : Last a (u++v) ↔ Last a v ∨ Clear a v ∧ Last a u := by
  simp [Last,first_append,Clear]

@[simp] theorem last_one : Last a [b] ↔ b = a := by
  simp [Last,first_cons,first_nil]

theorem last_cons : Last a (b::u) ↔ Last a u ∨ Clear a u ∧ b = a := by
  simpa only [List.singleton_append,last_one] using (last_append (a := a) (u := [b]) (v := u))

def Reduced : List L → Prop
  | [] => True
  | a::u => Reduced u ∧ ¬ First (bar a) u

@[simp] theorem red_nil : Reduced ([] : List L) := trivial

theorem red_cons : Reduced (a::u) ↔ Reduced u ∧ ¬First (bar a) u := by rw [Reduced]

theorem Shuffle.red (h : Shuffle u v) : Reduced u ↔ Reduced v := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [red_cons,red_cons,ih,h.first]
  | @swap a b e w =>
    have ea : a ≠ bar b := by
      intro h
      rw [h,ind_bar] at e
      exact Alphabet.irrefl _ e
    have eb : b ≠ bar a := by
      intro h
      rw [h,ind_bar'] at e
      exact Alphabet.irrefl _ e
    simp only [red_cons,first_cons,ea,eb,ind_bar,e,Alphabet.symm e]
    tauto
  | trans _ _ ih ik => exact ih.trans ik

/-- A cancellation across a concatenation amounts to adjacent inverse
choices at the ends of the two traces. -/
theorem reduced_join : Reduced (u++v) ↔
    Reduced u ∧ Reduced v ∧ ∀ a, Last a u → ¬ First (bar a) v := by
  induction u with
  | nil => simp [Last,first_nil]
  | cons x u ih =>
    rw [List.cons_append,red_cons,ih,first_append,red_cons]
    constructor
    · rintro ⟨⟨h,k,l⟩,f⟩
      refine ⟨⟨h,fun e => f (Or.inl e)⟩,k,?_⟩
      intro a e he
      rcases last_cons.mp e with e|⟨eu,rfl⟩
      · exact l _ e he
      exact f (Or.inr ⟨clear_bar.mpr eu,he⟩)
    · rintro ⟨⟨h,e⟩,k,l⟩
      refine ⟨⟨h,k,fun a ha => l a (last_cons.mpr (Or.inl ha))⟩,?_⟩
      rintro (he|⟨he,hh⟩)
      · exact e he
      exact l x (last_cons.mpr (Or.inr ⟨clear_bar.mp he,rfl⟩)) hh

theorem Reduced.left (h : Reduced (u++v)) : Reduced u := (reduced_join.mp h).1
theorem Reduced.right (h : Reduced (u++v)) : Reduced v := (reduced_join.mp h).2.1

theorem Reduced.reverse (h : Reduced u) : Reduced u.reverse := by
  induction u with
  | nil => exact red_nil
  | cons x u ih =>
    obtain ⟨hu,hf⟩ := red_cons.mp h
    rw [List.reverse_cons,reduced_join]
    refine ⟨ih hu,by simp [red_cons,first_nil],?_⟩
    intro a ha he
    have eq : x = bar a := by simpa [first_cons,first_nil] using he
    apply hf
    rw [eq,Alphabet.inv_inv]
    simpa [Last] using ha

end Trace
end OrientedLatticeShift
