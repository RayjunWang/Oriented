import OrientedShift.Trace
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs

/-!
The partially commutative group of words. The normal form algorithm deletes
only forced cancellations. In particular it can be used with partial actions.
-/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {L : Type} [Alphabet L] {a b : L} {u v w : List L}

open Classical in
def push (a : L) (u : List L) : List L :=
  if h : First (bar a) u then h.expose.choose else a::u

theorem push_pop (h : Shuffle u (bar a::v)) : Shuffle (push a u) v := by
  have e := (h.first _).mpr (first_cons_self _ _)
  rw [push,dif_pos e]
  exact (e.expose.choose_spec.symm.trans h).cons_cancel

theorem push_keep (h : ¬ First (bar a) u) : push a u = a::u := by
  rw [push,dif_neg h]

theorem push_cases (a : L) (u : List L) :
    (¬First (bar a) u ∧ push a u = a::u) ∨ Shuffle u (bar a::push a u) := by
  by_cases h : First (bar a) u
  · right
    rw [push,dif_pos h]
    exact h.expose.choose_spec
  exact Or.inl ⟨h,push_keep h⟩

theorem Shuffle.push_eq (h : Shuffle u v) (a : L) : Shuffle (push a u) (push a v) := by
  rcases push_cases a u with ⟨e,k⟩|k
  · rw [k,push_keep (mt (h.first _).mpr e)]
    exact h.cons _
  exact (push_pop (h.symm.trans k)).symm

theorem Reduced.push_red (h : Reduced u) (a : L) : Reduced (push a u) := by
  rcases push_cases a u with ⟨e,k⟩|k
  · rw [k]; exact red_cons.mpr ⟨h,e⟩
  exact (red_cons.mp (k.red.mp h)).1

theorem push_inv (h : Reduced u) (a : L) : Shuffle (push a (push (bar a) u)) u := by
  rcases push_cases (bar a) u with ⟨_,k⟩|k
  · rw [k]
    exact push_pop (.refl _)
  rw [Alphabet.inv_inv] at k
  rw [push_keep (red_cons.mp (k.red.mp h)).2]
  exact k.symm

theorem push_swap_pop (hab : independent a b) (ha : First (bar a) u) :
    Shuffle (push a (push b u)) (push b (push a u)) := by
  obtain ⟨w,h⟩ := ha.expose
  have ih : independent (bar b) (bar a) := by simpa using Alphabet.symm hab
  have ib : independent b (bar a) := by simpa using Alphabet.symm hab
  have e : Shuffle (push b u) (bar a::push b w) := by
    rcases push_cases b w with ⟨f,k⟩|k
    · have g : ¬First (bar b) u := by
        rw [h.first,first_cons]
        exact fun hh => hh.elim (Ne.symm (ind_ne ih)) (fun z => f z.2)
      rw [push_keep g,k]
      exact (h.cons b).trans (.swap ib w)
    exact push_pop ((h.trans (k.cons _)).trans (.swap (Alphabet.symm ih) _))
  exact (push_pop e).trans ((push_pop h).push_eq b).symm

theorem push_swap (hab : independent a b) (u : List L) :
    Shuffle (push a (push b u)) (push b (push a u)) := by
  by_cases ha : First (bar a) u
  · exact push_swap_pop hab ha
  by_cases hb : First (bar b) u
  · exact (push_swap_pop (Alphabet.symm hab) hb).symm
  have ia : independent (bar a) b := ind_bar.mpr hab
  have ib : independent (bar b) a := ind_bar.mpr (Alphabet.symm hab)
  rw [push_keep ha,push_keep hb,push_keep,push_keep]
  · exact .swap hab _
  · rw [first_cons]; exact fun h => h.elim (Ne.symm (ind_ne ib)) (fun z => hb z.2)
  rw [first_cons]; exact fun h => h.elim (Ne.symm (ind_ne ia)) (fun z => ha z.2)

def normal : List L → List L
  | [] => []
  | a::u => push a (normal u)

@[simp] theorem normal_nil : normal ([] : List L) = [] := rfl

@[simp] theorem normal_cons (a : L) (u : List L) : normal (a::u) = push a (normal u) := rfl

theorem normal_red (u : List L) : Reduced (normal u) := by
  induction u with
  | nil => exact red_nil
  | cons x u ih => exact ih.push_red x

theorem Reduced.normal_eq (h : Reduced u) : normal u = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨e,f⟩ := red_cons.mp h
    rw [normal_cons,ih e,push_keep f]

theorem normal_short (u : List L) : (normal u).length ≤ u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons a u ih =>
    rw [normal_cons,List.length_cons]
    rcases push_cases a (normal u) with ⟨_,k⟩|k
    · rw [k,List.length_cons]; omega
    have e := k.len
    rw [List.length_cons] at e
    omega

/-- Word equivalence permits both cancellations and insertions. -/
inductive Rel : List L → List L → Prop
  | refl (u : List L) : Rel u u
  | cons (a : L) {u v : List L} (h : Rel u v) : Rel (a::u) (a::v)
  | swap {a b : L} (h : independent a b) (u : List L) : Rel (a::b::u) (b::a::u)
  | pop (a : L) (u : List L) : Rel (a::bar a::u) u
  | symm {u v : List L} (h : Rel u v) : Rel v u
  | trans {u v w : List L} (h : Rel u v) (k : Rel v w) : Rel u w

theorem Shuffle.rel (h : Shuffle u v) : Rel u v := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => exact .cons x ih
  | swap e w => exact .swap e w
  | trans _ _ h k => exact .trans h k

theorem Rel.canonical (h : Rel u v) : Shuffle (normal u) (normal v) := by
  induction h with
  | refl => exact .refl _
  | cons x _ ih => exact ih.push_eq x
  | swap e w => exact push_swap e _
  | pop x w => exact push_inv (normal_red w) x
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k

theorem rel_normal (u : List L) : Rel u (normal u) := by
  induction u with
  | nil => exact .refl _
  | cons x u ih =>
    rw [normal_cons]
    refine (ih.cons x).trans ?_
    rcases push_cases x (normal u) with ⟨_,k⟩|k
    · rw [k]; exact .refl _
    exact (k.rel.cons _).trans (.pop _ _)

theorem Rel.left (p : List L) (h : Rel u v) : Rel (p++u) (p++v) := by
  induction p with
  | nil => exact h
  | cons x _ ih => exact .cons x ih

theorem Rel.right (h : Rel u v) (p : List L) : Rel (u++p) (v++p) := by
  induction h with
  | refl => exact .refl _
  | cons x _ ih => exact .cons x ih
  | swap e w => exact .swap e (w++p)
  | pop x w => exact .pop x (w++p)
  | symm _ ih => exact .symm ih
  | trans _ _ h k => exact .trans h k

theorem Rel.append (h : Rel u v) {x y : List L} (l : Rel x y) : Rel (u++x) (v++y) :=
  (h.right x).trans (l.left v)

def back (u : List L) := u.reverse.map bar

@[simp] theorem back_nil : back ([] : List L) = [] := rfl
@[simp] theorem back_cons : back (a::u) = back u ++ [bar a] := by
  simp only [back,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
@[simp] theorem back_append : back (u++v) = back v ++ back u := by
  simp only [back,List.reverse_append,List.map_append]
@[simp] theorem back_back : back (back u) = u := by
  induction u <;> simp [*]
@[simp] theorem length_back : (back u).length = u.length := by simp [back]

theorem back_left (u : List L) : Rel (back u ++ u) [] := by
  induction u with
  | nil => exact .refl _
  | cons a u ih =>
    rw [back_cons,List.append_assoc,List.singleton_append]
    have h := Rel.pop (bar a) u
    rw [Alphabet.inv_inv] at h
    exact (h.left _).trans ih

def wordSetoid (L : Type) [Alphabet L] : Setoid (List L) :=
  ⟨Rel,Rel.refl,@Rel.symm _ _,@Rel.trans _ _⟩

def G (L : Type) [Alphabet L] := Quotient (wordSetoid L)

def word (u : List L) : G L := Quotient.mk _ u

theorem Rel.eq (h : Rel u v) : word u = word v := Quotient.sound h

theorem Shuffle.eq (h : Shuffle u v) : word u = word v := h.rel.eq

theorem eq_rel (h : word u = word v) : Rel u v := Quotient.exact h

theorem Reduced.unique (hu : Reduced u) (hv : Reduced v) (h : word u = word v) :
    Shuffle u v := by
  simpa only [hu.normal_eq,hv.normal_eq] using (eq_rel h).canonical

theorem exists_word (g : G L) : ∃ u, word u = g := by
  refine Quotient.inductionOn g ?_
  exact fun u => ⟨u,rfl⟩

def rep (g : G L) : List L := normal (exists_word g).choose
theorem rep_red (g : G L) : Reduced (rep g) := normal_red _

@[simp] theorem word_rep (g : G L) : word (rep g) = g :=
  (rel_normal _).eq.symm.trans (exists_word g).choose_spec

instance : One (G L) := ⟨word []⟩
instance : Mul (G L) :=
  ⟨Quotient.lift₂ (fun u v : List L => word (u++v)) (fun _ _ _ _ h k =>
    (Rel.append h k).eq)⟩
instance : Inv (G L) := ⟨fun g => word (back (rep g))⟩

@[simp] theorem word_nil : word ([] : List L) = 1 := rfl
theorem word_append (u v : List L) : word (u++v) = word u * word v := rfl

instance : Group (G L) where
  mul_assoc g h k := by
    obtain ⟨u,rfl⟩ := exists_word g
    obtain ⟨v,rfl⟩ := exists_word h
    obtain ⟨w,rfl⟩ := exists_word k
    simp only [← word_append,List.append_assoc]
  one_mul g := by
    obtain ⟨u,rfl⟩ := exists_word g
    rfl
  mul_one g := by
    obtain ⟨u,rfl⟩ := exists_word g
    change word (u++[]) = _
    rw [List.append_nil]
  inv_mul_cancel g := by
    change word (back (rep g)) * g = 1
    simpa only [word_append,word_rep,word_nil] using (back_left (rep g)).eq

@[simp] theorem word_back (u : List L) : word (back u) = (word u)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (back_left u).eq).symm

def gen (a : L) := word [a]

theorem word_cons (a : L) (u : List L) : word (a::u) = gen a * word u := rfl

@[simp] theorem gen_bar (a : L) : gen (bar a) = (gen a)⁻¹ := word_back [a]

theorem gen_swap (h : independent a b) : gen a * gen b = gen b * gen a :=
  (Shuffle.swap h []).eq

def len (g : G L) := (rep g).length

theorem Reduced.length_eq (h : Reduced u) : len (word u) = u.length :=
  ((rep_red _).unique h (word_rep _)).len

theorem len_le (u : List L) : len (word u) ≤ u.length := by
  rw [(rel_normal u).eq,(normal_red _).length_eq]
  exact normal_short _

@[simp] theorem len_one : len (1 : G L) = 0 := red_nil.length_eq

@[simp] theorem gen_len (a : L) : len (gen a) = 1 :=
  Reduced.length_eq (u := [a]) (by simp [red_cons,first_nil])

theorem len_pos {g : G L} : 0 < len g ↔ g ≠ 1 := by
  constructor
  · rintro e rfl; simp at e
  intro h
  by_contra e
  apply h
  have er : rep g = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt e))
  rw [← word_rep g,er,word_nil]

theorem len_mul (g h : G L) : len (g*h) ≤ len g + len h := by
  simpa only [word_append,word_rep,List.length_append,len] using len_le (rep g ++ rep h)

theorem len_inv_le (g : G L) : len g⁻¹ ≤ len g := by
  simpa only [word_back,word_rep,length_back,len] using len_le (back (rep g))

@[simp] theorem len_inv (g : G L) : len g⁻¹ = len g :=
  Nat.le_antisymm (len_inv_le g) (by simpa using len_inv_le g⁻¹)

theorem red_of_len (h : len (word u) = u.length) : Reduced u := by
  induction u with
  | nil => exact red_nil
  | cons x u ih =>
    have he := len_mul (gen x) (word u)
    rw [← word_cons,gen_len,h,List.length_cons] at he
    have h' := ih (Nat.le_antisymm (len_le u) (by omega))
    refine red_cons.mpr ⟨h',?_⟩
    intro hx
    obtain ⟨p,hp⟩ := hx.expose
    have e := (hp.cons x).eq.trans (Rel.pop x p).eq
    rw [e,List.length_cons,hp.len,List.length_cons] at h
    have := len_le p
    omega

theorem Reduced.back_red (h : Reduced u) : Reduced (back u) := by
  apply red_of_len
  rw [word_back,len_inv,length_back,h.length_eq]

section Lift
variable {H : Type} [Group H]

def value (f : L → H) : List L → H
  | [] => 1
  | a::u => f a * value f u

omit [Alphabet L] in
theorem value_append (f : L → H) (u v : List L) :
    value f (u++v) = value f u * value f v := by
  induction u <;> simp [value, *,mul_assoc]

structure Rules (f : L → H) : Prop where
  inv : ∀ a, f (bar a) = (f a)⁻¹
  swap : ∀ {a b}, independent a b → f a * f b = f b * f a

theorem Rel.value_eq (h : Rel u v) {f : L → H} (r : Rules f) : value f u = value f v := by
  induction h with
  | refl => rfl
  | cons x _ ih => simp only [value,ih]
  | swap e _ => simp only [value,← mul_assoc,r.swap e]
  | pop x w => simp [value,r.inv]
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k

def lift (f : L → H) (r : Rules f) : G L →* H where
  toFun := Quotient.lift (value f) (fun _ _ h => Rel.value_eq h r)
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨u,rfl⟩ := exists_word g
    obtain ⟨v,rfl⟩ := exists_word h
    exact value_append f u v

theorem lift_word (f : L → H) (r : Rules f) (u : List L) : lift f r (word u) = value f u := rfl

@[simp] theorem lift_gen (f : L → H) (r : Rules f) (a : L) : lift f r (gen a) = f a :=
  mul_one _

theorem hom_ext {f g : G L →* H} (h : ∀ a, f (gen a) = g (gen a)) : f = g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨u,rfl⟩ := exists_word x
  induction u <;> simp [word_cons, *]

end Lift

end

end Trace
end OrientedLatticeShift
