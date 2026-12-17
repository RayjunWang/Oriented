import OrientedShift.Girth
import OrientedShift.Transport
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Simultaneous changes of a column of a periodic coloring.
The two-site equation in a route system is the unit-cube condition. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Sites

open Trace Tokens

noncomputable section

variable {N D k : ℕ} {V : Type} {E : Network V} {I : Type} [AddCommGroup I] [One I]
  {u v : List (Edge E)} {i j : I}

def spell (i : I) (u : List (Edge E)) : B I E := word (u.map (Slot.mk i))

@[simp] theorem spell_nil (i : I) : spell (E := E) i [] = 1 := rfl

theorem spell_cons (i : I) (a : Edge E) (u : List (Edge E)) :
    spell i (a::u) = gen (⟨i,a⟩ : Slot I E) * spell i u := rfl

theorem spell_append (i : I) (u v : List (Edge E)) :
    spell i (u++v) = spell i u * spell i v := by simp only [spell,List.map_append,word_append]

theorem spell_back (i : I) (u : List (Edge E)) : spell i (back u) = (spell i u)⁻¹ := by
  have e : (back u).map (Slot.mk i) = back (u.map (Slot.mk i)) := by
    simp only [back,List.map_reverse,List.map_map]
    rfl
  rw [spell,e,word_back,spell]

@[simp] theorem spin_spell (g i : I) (u : List (Edge E)) :
    spin g (spell i u) = spell (i+g) u := by
  induction u <;> simp [spell_cons, *]

theorem len_spell (i : I) (u : List (Edge E)) : len (spell i u) ≤ u.length := by
  simpa [spell] using len_le (u.map (Slot.mk i))

theorem commute_spell (e : i ≠ j) (h : Near i j → ∀ a ∈ u, ∀ b ∈ v, independent a b) :
    Commute (spell i u) (spell j v) := by
  apply Shuffle.eq (u := u.map (Slot.mk i) ++ v.map (Slot.mk j))
    (v := v.map (Slot.mk j) ++ u.map (Slot.mk i))
  apply shuffle_blocks
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  exact ⟨e,fun n => h n x hx y hy⟩

def Cube (u v w x y z : List (Edge E)) : Prop :=
  spell (0 : J) u * spell (1 : J) v * spell 0 w * spell 1 x * spell 0 y * spell 1 z = 1

def embedPos (s : RingSite N) (i : J) := i.val + s

theorem embed_inj (s : RingSite N) : Function.Injective (embedPos s) := by
  intro i j h
  unfold embedPos at h
  have e := congrArg (lane N) (add_right_cancel h)
  rw [map_natCast,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at e
  exact e

def embedPair (s : RingSite N) (E : Network V) : Relabel (Slot J E) (Slot (RingSite N) E) where
  f a := ⟨embedPos s a.pos,a.move⟩
  inv _ := rfl
  ind h := ⟨fun e => h.1 (embed_inj s e),fun _ => h.2 (near3 h.1)⟩

theorem embed_spell (s : RingSite N) (i : J) (u : List (Edge E)) :
    (embedPair s E).hom (spell i u) = spell (embedPos s i) u := by
  rw [spell,Relabel.map_word,List.map_map]; rfl

theorem Cube.place {w x y z : List (Edge E)} (h : Cube u v w x y z) (s : RingSite N) :
    spell s u * spell (s+1) v * spell s w * spell (s+1) x * spell s y * spell (s+1) z = 1 := by
  have e := congrArg (embedPair s E).hom h
  have e0 : embedPos s 0 = s := by simp [embedPos]
  have e1 : embedPos s 1 = s+1 := by rw [embedPos,show (1:J).val = 1 by decide,Nat.cast_one,add_comm]
  simpa only [map_mul,map_one,embed_spell,e0,e1] using e

def Diamond {C : Type} (R : C → C → Prop) (a b c d : C) :=
  R a b ∧ R b d ∧ R a c ∧ R c d

def Box {C : Type} (R : C → C → Prop) (a b c d e f g h : C) :=
  R a b ∧ R a c ∧ R a d ∧ R b e ∧ R c e ∧ R b f ∧ R d f ∧ R c g ∧ R d g ∧
  R e h ∧ R f h ∧ R g h

/-- Each change keeps the two neighbors fixed. The cube equation compares
the six monotone three-step paths. -/
structure Routes {C : Type} (R : C → C → Prop) (E : Network V) (D : ℕ) where
  col : C → V
  path : C → C → C → C → List (Edge E)
  distinct : ∀ {a b}, R a b → col a ≠ col b
  walk : ∀ {a b c d}, Diamond R a b c d → Walk (path a b c d) (col b) (col c)
  avoids : ∀ {a b c d}, Diamond R a b c d → ∀ e ∈ path a b c d, ¬e.has (col a) ∧ ¬e.has (col d)
  bound : ∀ {a b c d}, Diamond R a b c d → (path a b c d).length ≤ D
  rev : ∀ {a b c d}, Diamond R a b c d → path a c b d = back (path a b c d)
  cube : ∀ {a b c d e f g h}, Box R a b c d e f g h →
    Cube (path a b c e) (path c e g h) (path a c d g) (path d g f h)
      (path a d b f) (path b f e h)

variable {x y : I → V}

theorem edit_one (h : Valid x) (a : Edge E) (s : x i = a.src)
    (e : ∀ j, Near i j → ¬a.has (x j)) :
    ∃ y, Act (⟨i,a⟩ : Slot I E) x y ∧ y i = a.dst ∧ ∀ j, j ≠ i → y j = x j := by
  classical
  let y (j : I) := if j = i then a.dst else x j
  have eq : y i = a.dst := if_pos rfl
  have f (j : I) (l : j ≠ i) : y j = x j := if_neg l
  refine ⟨y,⟨s,eq,f,h,?_⟩,eq,f⟩
  intro j k n
  by_cases hj : j = i
  · subst j
    have hk : k ≠ i := by rintro rfl; exact h _ _ n rfl
    rw [eq,f k hk]
    exact fun l => e k n (.inr l.symm)
  by_cases hk : k = i
  · subst k
    rw [eq,f j hj]
    exact fun l => e j (near_symm n) (.inr l)
  rw [f j hj,f k hk]
  exact h _ _ n

theorem edit_path {r : V} (h : Valid x) (p : Walk u (x i) r)
    (e : ∀ a ∈ u, ∀ j, Near i j → ¬a.has (x j)) :
    ∃ y, Legal (motion I E) (spell i u) x y ∧ y i = r ∧ ∀ j, j ≠ i → y j = x j := by
  induction u generalizing x with
  | nil => exact ⟨x,by simp,walk_nil.mp p,fun _ _ => rfl⟩
  | cons a u ih =>
    obtain ⟨s,k⟩ := walk_cons.mp p
    obtain ⟨y,hy,hyi,hyj⟩ := edit_one h a s (e a (by simp))
    have pe (b : Edge E) (hb : b ∈ u) (j : I) (n : Near i j) : ¬b.has (y j) := by
      rw [hyj j (by rintro rfl; exact h _ _ n rfl)]
      exact e _ (List.mem_cons_of_mem _ hb) _ n
    obtain ⟨z,hz,hzi,hzj⟩ := ih hy.ok' (by rw [hyi]; exact k) pe
    exact ⟨z,(legal_gen.mpr hy).mul hz,hzi,fun j l => (hzj _ l).trans (hyj _ l)⟩

section
variable {A H : Type} [Group H] {f g : A → H} {l t : List A}

/-- Ordered multiplication. Independence will allow us to change the
enumeration when our indices wrap around the period. -/
def batch (f : A → H) (l : List A) := (l.map f).prod

@[simp] theorem batch_nil (f : A → H) : batch f [] = 1 := rfl
@[simp] theorem batch_cons (f : A → H) (a : A) (l : List A) :
    batch f (a::l) = f a * batch f l := by simp [batch]

theorem batch_central {b : H} (h : ∀ a ∈ l, Commute b (f a)) :
    Commute b (batch f l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons a l ih =>
    rw [batch_cons]
    exact (h a (by simp)).mul_right (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem batch_perm (h : l.Perm t) (e : ∀ a b, a ≠ b → Commute (f a) (f b)) :
    batch f l = batch f t := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [batch_cons,batch_cons,ih]
  | swap a b l =>
    by_cases z : b = a
    · subst b; rfl
    simp only [batch_cons,← mul_assoc,(e b a z).eq]
  | trans _ _ ih ik => exact ih.trans ik

theorem batch_mul (h : l.Nodup) (e : ∀ a b, a ≠ b → Commute (f a) (g b)) :
    batch f l * batch g l = batch (fun a => f a * g a) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    have c : Commute (g a) (batch f l) :=
      batch_central (fun b hb => (e b a (by rintro rfl; contradiction)).symm)
    rw [batch_cons,batch_cons,batch_cons,← ih hl,mul_assoc,← mul_assoc (batch f l),
      ← c.eq,mul_assoc,mul_assoc]

theorem batch_inv (h : l.Nodup) (e : ∀ a b, a ≠ b → Commute (f a) (f b)) :
    batch (fun a => (f a)⁻¹) l = (batch f l)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    have c : Commute (f a) (batch f l) :=
      batch_central (fun b hb => e a b (by rintro rfl; contradiction))
    rw [batch_cons,batch_cons,ih hl,c.eq,mul_inv_rev]

theorem batch_map {H' : Type} [Group H'] (φ : H →* H') (f : A → H) (l : List A) :
    φ (batch f l) = batch (fun i => φ (f i)) l := by
  induction l <;> simp [ *]

theorem batch_bound {f : A → B I E} (h : ∀ a, len (f a) ≤ D) (l : List A) :
    len (batch f l) ≤ l.length * D := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [batch_cons,List.length_cons,Nat.succ_mul l.length,Nat.add_comm _ D]
    exact (len_mul _ _).trans (Nat.add_le_add (h _) ih)

end

end

end Sites
end OrientedLatticeShift
