import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic

/-! Paths changing one coordinate at a time in a finite product.
A transition is computed at any parameter safe for that coordinate.
A common safe parameter for a pair gives the square relation. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Charts

noncomputable section

variable {I A P K : Type} [Group K]
  {x y z : I → A} {i j : I} {S T : A → Prop} {g h : K}

def In (S : A → Prop) (x : I → A) : Prop := ∀ i, S (x i)
def Apart (i : I) (x y : I → A) : Prop := ∀ j, j ≠ i → x j = y j

structure Chart (I A P K : Type) [Group K] where
  read : (I → A) → P → K
  safe : I → P → Prop
  common : ∀ i j, ∃ p, safe i p ∧ safe j p

variable {C : Chart I A P K}

def Chart.gap (C : Chart I A P K) (p : P) (x y : I → A) := C.read x p * (C.read y p)⁻¹

def Chart.step (C : Chart I A P K) (i : I) (x y : I → A) := C.gap (C.common i i).choose x y

def Flat (C : Chart I A P K) (S : A → Prop) : Prop :=
  ∀ {x y : I → A} {i}, In S x → In S y → Apart i x y →
    ∀ p, C.safe i p → C.step i x y = C.gap p x y

theorem Flat.triangle (hf : Flat C S) (hx : In S x) (hy : In S y) (hz : In S z)
    (e : Apart i x y) (f : Apart i y z) :
    C.step i x y * C.step i y z = C.step i x z := by
  obtain ⟨p,hp,_⟩ := C.common i i
  have l : Apart i x z := fun j ne => (e j ne).trans (f j ne)
  rw [hf hx hy e p hp,hf hy hz f p hp,hf hx hz l p hp]
  simp [Chart.gap,mul_assoc]

theorem Flat.square {t : I → A} (hf : Flat C S) (hx : In S x) (hy : In S y)
    (hz : In S z) (ht : In S t) (e : Apart i x y) (f : Apart j y t)
    (l : Apart j x z) (m : Apart i z t) :
    C.step i x y * C.step j y t = C.step j x z * C.step i z t := by
  obtain ⟨p,hi,hj⟩ := C.common i j
  rw [hf hx hy e p hi,hf hy ht f p hj,hf hx hz l p hj,hf hz ht m p hi]
  simp [Chart.gap,mul_assoc]

inductive Path (C : Chart I A P K) (S : A → Prop) : (I → A) → (I → A) → K → Prop
  | nil {x : I → A} (e : In S x) : Path C S x x 1
  | cons {x y z : I → A} {g : K} (i : I) (e : In S x) (d : Apart i x y)
      (r : Path C S y z g) : Path C S x z (C.step i x y * g)

theorem Path.start (p : Path C S x y g) : In S x := by cases p <;> assumption

theorem Path.finish (p : Path C S x y g) : In S y := by
  induction p with
  | nil e => exact e
  | cons _ _ _ _ ih => exact ih

theorem Path.join (p : Path C S x y g) (q : Path C S y z h) : Path C S x z (g*h) := by
  induction p with
  | nil => rw [one_mul]; exact q
  | cons i e l _ ih => rw [mul_assoc]; exact .cons i e l (ih q)

theorem Path.widen (p : Path C S x y g) (e : ∀ a, S a → T a) : Path C T x y g := by
  induction p with
  | nil k => exact .nil (fun i => e _ (k i))
  | cons i k l _ ih => exact .cons i (fun j => e _ (k j)) l ih

open Classical in
def set (x y : I → A) (i : I) : I → A := fun j => if j = i then y i else x j

theorem set_ok (hx : In S x) (hy : In S y) (i : I) : In S (set x y i) := by
  intro j
  unfold set; split
  · exact hy _
  exact hx _

theorem set_apart (x y : I → A) (i : I) : Apart i x (set x y i) := by
  intro j h; simp [set,h]

theorem set_equal (e : Apart i x y) (z : I → A) : set x z i = set y z i := by
  funext j
  by_cases f : j = i
  · simp [set,f]
  simp [set,f,e j f]

theorem set_other (e : Apart i x y) (z : I → A) (j : I) : Apart i (set x z j) (set y z j) := by
  intro k h
  simp [set,e k h]

def takePath (C : Chart I A P K) (z : I → A) : List I → (I → A) → K
  | [], _ => 1
  | j::l, x => C.step j x (set x z j) * takePath C z l (set x z j)

theorem takePath_path (C : Chart I A P K) (hz : In S z) (l : List I) (hx : In S x)
    (e : ∀ i, i ∉ l → x i = z i) : Path C S x z (takePath C z l x) := by
  induction l generalizing x with
  | nil =>
    have eq : x = z := funext fun i => e i (by simp)
    subst z
    exact .nil hx
  | cons i l ih =>
    refine .cons i hx (set_apart x z i) (ih (set_ok hx hz _) ?_)
    intro j hj
    by_cases ne : j = i
    · simp [set,ne]
    simp [set,ne,e j (by simp [ne,hj])]

theorem Flat.telescope (hf : Flat C S) (hz : In S z) (l : List I) (hi : i ∈ l)
    (hx : In S x) (hy : In S y) (e : Apart i x y) :
    takePath C z l x = C.step i x y * takePath C z l y := by
  induction l generalizing x y with
  | nil => contradiction
  | cons j l ih =>
    rw [takePath,takePath]
    have h := set_ok hy hz j
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [set_equal e z,← mul_assoc,hf.triangle hx hy h e (set_apart _ _ _)]
    have k := set_ok hx hz j
    have s := set_other e z j
    rw [ih hi k h s,← mul_assoc,← mul_assoc,← hf.square hx hy k h e
      (set_apart _ _ _) (set_apart _ _ _) s]

variable [Fintype I]

theorem connect (C : Chart I A P K) (hx : In S x) (hy : In S y) : ∃ g, Path C S x y g :=
  ⟨_,takePath_path C hy Finset.univ.toList hx (fun i h => (h (by simp)).elim)⟩

theorem Path.eval (p : Path C S x y g) (hf : Flat C S) (hz : In S z) :
    takePath C z Finset.univ.toList x = g * takePath C z Finset.univ.toList y := by
  induction p with
  | nil => simp
  | cons i e l p ih =>
    rw [hf.telescope hz _ (i := i) (by simp) e p.start l,ih,mul_assoc]

theorem Path.unique (p : Path C S x y g) (q : Path C S x y h) (hf : Flat C S) : g = h :=
  mul_right_cancel ((p.eval hf p.start).symm.trans (q.eval hf p.start))

def const (I : Type) (a : A) : I → A := fun _ => a

def direct (C : Chart I A P K) (a b : A) :=
  takePath C (const I b) Finset.univ.toList (const I a)

theorem direct_path (C : Chart I A P K) {a b : A} (ha : S a) (hb : S b) :
    Path C S (const I a) (const I b) (direct C a b) :=
  takePath_path C (fun _ => hb) _ (fun _ => ha) (fun _ h => (h (by simp)).elim)

theorem direct_join {a b c : A} (hf : Flat C S) (ha : S a) (hb : S b) (hc : S c) :
    direct C a b * direct C b c = direct C a c :=
  ((direct_path C ha hb).join (direct_path C hb hc)).unique (direct_path C ha hc) hf

/-- Allowed palettes can be mixed pointwise. A fresh palette can always
be chosen for a comparison involving up to four of the input labels. -/
structure Mixing (A : Type) where
  pair : A → A → Prop
  refl : ∀ a, pair a a
  symm : ∀ {a b}, pair a b → pair b a
  hub : ∀ a b c d, ∃ z, pair a z ∧ pair b z ∧ pair c z ∧ pair d z

def Mixing.clique (M : Mixing A) (S : A → Prop) : Prop := ∀ a b, S a → S b → M.pair a b

def Compatible (M : Mixing A) (C : Chart I A P K) :=
  ∀ S, M.clique S → Flat C S

variable {M : Mixing A} {a b c : A}

def Pair (a b : A) (x : A) := x = a ∨ x = b

theorem pair_ok (h : M.pair a b) : M.clique (Pair a b) := by
  rintro _ _ (rfl|rfl) (rfl|rfl)
  · exact M.refl _
  · exact h
  · exact M.symm h
  exact M.refl _

theorem Compatible.triple (hf : Compatible M C)
    (ab : M.pair a b) (bc : M.pair b c) (ac : M.pair a c) :
    direct C a b * direct C b c = direct C a c := by
  let S (x : A) := x=a ∨ x=b ∨ x=c
  have ok : M.clique S := by
    rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) <;>
      first | exact M.refl _ | assumption | apply M.symm; assumption
  exact direct_join (hf S ok) (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))

theorem Compatible.cancel (hf : Compatible M C) (ab : M.pair a b) :
    direct C a b * direct C b a = 1 := by
  have k : Flat C (Pair a b) := hf _ (pair_ok ab)
  rw [hf.triple ab (M.symm ab) (M.refl a)]
  exact (direct_path C (S := Pair a b) (.inl rfl) (.inl rfl)).unique
    (.nil (fun _ => .inl rfl)) k

def bridge (M : Mixing A) (C : Chart I A P K) (a b : A) :=
  let z := (M.hub a b a b).choose
  direct C a z * direct C z b

theorem Compatible.bridge_eq (hf : Compatible M C) (ac : M.pair a c) (bc : M.pair b c) :
    bridge M C a b = direct C a c * direct C c b := by
  let z := (M.hub a b a b).choose
  have az : M.pair a z := (M.hub a b a b).choose_spec.1
  have bz : M.pair b z := (M.hub a b a b).choose_spec.2.1
  obtain ⟨w,aw,bw,cw,zw⟩ := M.hub a b c z
  change direct C a z * direct C z b = _
  rw [← hf.triple aw (M.symm zw) az,← hf.triple zw (M.symm bw) (M.symm bz),
    ← hf.triple aw (M.symm cw) ac,← hf.triple cw (M.symm bw) (M.symm bc)]
  rw [mul_assoc,mul_assoc (direct C a w) (direct C w c),
    ← mul_assoc (direct C w z),← mul_assoc (direct C w c),
    hf.cancel (M.symm zw),hf.cancel (M.symm cw)]

theorem Compatible.join (hf : Compatible M C) (a b c : A) :
    bridge M C a b * bridge M C b c = bridge M C a c := by
  obtain ⟨z,az,bz,cz,_⟩ := M.hub a b c a
  rw [hf.bridge_eq az bz,hf.bridge_eq bz cz,hf.bridge_eq az cz,
    mul_assoc,← mul_assoc (direct C z b),hf.cancel (M.symm bz),one_mul]

theorem Compatible.one (hf : Compatible M C) (a : A) : bridge M C a a = 1 :=
  mul_left_cancel ((hf.join a a a).trans (mul_one _).symm)

end

end Charts
end OrientedLatticeShift
