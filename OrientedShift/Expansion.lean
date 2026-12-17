import OrientedShift.Straighten
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.Ring.Nat

/-! Replacing each letter by its entire orbit. A dependence in the
quotient alphabet must be visible at each copy of a letter. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {A B : Type} [Alphabet A] [Alphabet B] {a b : A} {u v : List A}

theorem first_of_member (ha : a ∈ u) (h : ∀ b ∈ u, a ≠ b → independent a b) :
    First a u := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    rw [first_cons]
    by_cases e : b = a
    · exact .inl e
    exact .inr ⟨h _ (by simp) (Ne.symm e),ih ((List.mem_cons.mp ha).resolve_left (Ne.symm e))
      (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem shuffle_family (h : u.Perm v)
    (he : ∀ a ∈ u, ∀ b ∈ u, a ≠ b → independent a b) : Shuffle u v := by
  induction u generalizing v with
  | nil => rw [List.perm_nil.mp h.symm]
  | cons a u ih =>
    have ea : a ∈ a::u := by simp
    have f := first_of_member (h.mem_iff.mp ea)
      (fun _ hb => he a ea _ (h.mem_iff.mpr hb))
    obtain ⟨w,k⟩ := f.expose
    have l := (h.trans k.perm).cons_inv
    exact ((ih l (fun _ ha _ hb =>
      he _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb))).cons a).trans k.symm

theorem shuffle_blocks (he : ∀ a ∈ u, Clear a v) : Shuffle (u++v) (v++u) := by
  induction u with
  | nil => simp; exact .refl _
  | cons a u ih =>
    have e := ih (fun b hb => he b (List.mem_cons_of_mem _ hb))
    exact (e.cons a).trans (Shuffle.slide (he a (by simp)) u).symm

theorem all_first (h : u.Nodup) (e : ∀ a ∈ u, First a v) :
    ∃ w, Shuffle v (u++w) := by
  induction u generalizing v with
  | nil => exact ⟨_,.refl _⟩
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.nodup_cons.mp h
    obtain ⟨p,hp⟩ := (e a (by simp)).expose
    have f (b : A) (hb : b ∈ u) : First b p := by
      rcases first_cons.mp ((hp.first b).mp (e b (List.mem_cons_of_mem _ hb))) with rfl|k
      · contradiction
      exact k.2
    obtain ⟨w,hw⟩ := ih hu f
    exact ⟨w,hp.trans (hw.cons a)⟩

/-- A uniform finite fiber above each small letter. -/
structure Expansion (A B : Type) [Alphabet A] [Alphabet B] (N : ℕ) where
  proj : B → A
  fiber : A → List B
  size : ∀ a, (fiber a).length = N
  nd : ∀ a, (fiber a).Nodup
  mem : ∀ {a b}, b ∈ fiber a ↔ proj b = a
  flip : ∀ a, proj (bar a) = bar (proj a)
  same : ∀ {a b}, proj a = proj b → a ≠ b → independent a b
  lift_ind : ∀ {a b}, independent (proj a) (proj b) → independent a b
  detect : ∀ {b a}, Clear b (fiber a) → independent (proj b) a

namespace Expansion
variable {N : ℕ} (E : Expansion A B N) {t : B}

theorem family (a : A) : ∀ b ∈ E.fiber a, ∀ c ∈ E.fiber a, b ≠ c → independent b c :=
  fun _ hb _ hc => E.same ((E.mem.mp hb).trans (E.mem.mp hc).symm)

theorem fiber_perm (a : A) {w : List B} (h : w.Nodup) (e : ∀ b, b ∈ w ↔ E.proj b = a) :
    Shuffle (E.fiber a) w :=
  shuffle_family ((List.perm_ext_iff_of_nodup (E.nd a) h).mpr
    (fun b => E.mem.trans (e b).symm)) (E.family a)

theorem fiber_flip (a : A) : Shuffle (E.fiber (bar a)) (back (E.fiber a)) := by
  have inj : Function.Injective (bar : B → B) := Function.LeftInverse.injective Alphabet.inv_inv
  apply E.fiber_perm
  · exact (List.reverse_perm _).nodup_iff.mpr (E.nd a) |>.map inj
  intro b
  simp only [back,List.mem_map,List.mem_reverse,E.mem]
  constructor
  · rintro ⟨c,hc,rfl⟩
    rw [E.flip,hc]
  intro e
  exact ⟨bar b,by rw [E.flip,e,Alphabet.inv_inv],Alphabet.inv_inv b⟩

theorem fiber_swap (h : independent a b) :
    Shuffle (E.fiber a ++ E.fiber b) (E.fiber b ++ E.fiber a) := by
  apply shuffle_blocks
  intro x hx y hy
  apply E.lift_ind
  rw [E.mem.mp hx,E.mem.mp hy]
  exact h

def hom : G A →* G B :=
  lift (fun a => word (E.fiber a)) ⟨fun a => (E.fiber_flip a).eq.trans (word_back _),
    fun h => (E.fiber_swap h).eq⟩

@[simp] theorem hom_gen (a : A) : E.hom (gen a) = word (E.fiber a) := lift_gen _ _ _

theorem hom_word (u : List A) : E.hom (word u) = word (u.flatMap E.fiber) := by
  induction u <;> simp [word_cons,word_append, *]

theorem project_first (h : First t (u.flatMap E.fiber)) : First (E.proj t) u := by
  induction u with
  | nil => exact (first_nil _ h).elim
  | cons a u ih =>
    rw [List.flatMap_cons,first_append] at h
    rw [first_cons]
    rcases h with h|⟨e,h⟩
    · exact .inl (E.mem.mp h.mem).symm
    exact .inr ⟨E.detect e,ih h⟩

theorem fiber_red (a : A) : Reduced (E.fiber a) := by
  suffices ∀ v : List B, (∀ b ∈ v, E.proj b = a) → Reduced v from
    this _ (fun _ h => E.mem.mp h)
  intro v
  induction v with
  | nil => exact fun _ => red_nil
  | cons b v ih =>
    intro e
    refine red_cons.mpr ⟨ih (fun c hc => e c (List.mem_cons_of_mem _ hc)),?_⟩
    intro h
    have f := e _ (List.mem_cons_of_mem _ h.mem)
    rw [E.flip,e b (by simp)] at f
    exact Alphabet.ne _ f

theorem red (h : Reduced u) : Reduced (u.flatMap E.fiber) := by
  induction u with
  | nil => exact red_nil
  | cons a u ih =>
    obtain ⟨r,t⟩ := red_cons.mp h
    rw [List.flatMap_cons,reduced_join]
    refine ⟨E.fiber_red _,ih r,?_⟩
    intro b hb hh
    have e := E.project_first hh
    rw [E.flip,E.mem.mp hb.mem] at e
    exact t e

theorem length (g : G A) : len (E.hom g) = N * len g := by
  have l (u : List A) : (u.flatMap E.fiber).length = N * u.length := by
    induction u <;> simp [ *,E.size,Nat.mul_succ,Nat.add_comm]
  have h := (E.red (rep_red g)).length_eq
  rw [l,← E.hom_word,word_rep] at h
  exact h

theorem injective (hN : 0 < N) : Function.Injective E.hom := by
  intro g h e
  by_contra ne
  have l := E.length (g*h⁻¹)
  rw [map_mul,map_inv,e,mul_inv_cancel,len_one] at l
  have hp := len_pos.mpr (show g*h⁻¹ ≠ 1 from fun ee => ne (mul_inv_eq_one.mp ee))
  exact (Nat.mul_pos hN hp).ne l

/-- An action on letters with finite orbits, exactly the fibers of E. -/
structure Orbit (T : Rotation B) : Prop where
  onto : Function.Surjective T.f
  stable : ∀ b, E.proj (T.f b) = E.proj b
  full : ∀ b c, E.proj b = E.proj c → ∃ k : ℕ, T.f^[k] b = c

variable {E} {T : Rotation B}

theorem Orbit.member (o : E.Orbit T) (a : A) :
    Shuffle (E.fiber a) ((E.fiber a).map T.f) := by
  apply E.fiber_perm a ((E.nd _).map T.inj)
  intro b
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact (o.stable _).trans (E.mem.mp hc)
  intro h
  obtain ⟨c,rfl⟩ := o.onto b
  exact List.mem_map.mpr ⟨c,E.mem.mpr ((o.stable c).symm.trans h),rfl⟩

theorem Orbit.fixed (o : E.Orbit T) (g : G A) : T.hom (E.hom g) = E.hom g := by
  obtain ⟨u,rfl⟩ := exists_word g
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [word_cons,map_mul,map_mul,ih,hom_gen,T.map_word,(o.member a).eq]

theorem Orbit.first_all (o : E.Orbit T) {u : List B} (h : Shuffle u (u.map T.f))
    {b : B} (hb : First b u) : ∀ a ∈ E.fiber (E.proj b), First a u := by
  intro a ha
  obtain ⟨n,rfl⟩ := o.full b a (E.mem.mp ha).symm
  induction n with
  | zero => exact hb
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply (h.first _).mpr
    apply T.first_map
    apply ih
    rw [Function.iterate_succ_apply',E.mem,o.stable] at ha
    exact E.mem.mpr ha

theorem Orbit.range (o : E.Orbit T) (hN : 0 < N) (g : G B) (hg : T.hom g = g) :
    ∃ h, E.hom h = g := by
  by_cases he : g = 1
  · exact ⟨1,by simp [he]⟩
  have h := (rep_red g).unique (T.map_red (rep_red g))
    (by rw [← T.map_word,word_rep,hg])
  have p : ∃ b, First b (rep g) := by
    have hp : rep g ≠ [] := List.length_pos_iff.mp (len_pos.mpr he)
    cases hh : rep g with
    | nil => exact (hp hh).elim
    | cons b u => exact ⟨b,first_cons_self _ _⟩
  obtain ⟨b,hb⟩ := p
  obtain ⟨v,hv⟩ := all_first (E.nd _) (o.first_all h hb)
  have eg : g = E.hom (gen (E.proj b)) * word v := by
    rw [hom_gen,← word_append,← hv.eq,word_rep]
  have ef : T.hom (word v) = word v := by
    rw [eg,map_mul,o.fixed] at hg
    exact mul_left_cancel hg
  have l : len (word v) < len g := by
    have lv := hv.len
    rw [List.length_append,E.size] at lv
    change len (word v) < (rep g).length
    have := len_le v
    omega
  obtain ⟨k,hk⟩ := o.range hN (word v) ef
  exact ⟨gen (E.proj b) * k,by rw [map_mul,hk,← eg]⟩
termination_by len g

theorem equivariant (E : Expansion A B N) {S : Rotation A} (onto : Function.Surjective T.f)
    (h : ∀ b, E.proj (T.f b) = S.f (E.proj b)) (g : G A) :
    T.hom (E.hom g) = E.hom (S.hom g) := by
  have perm (a : A) : Shuffle (E.fiber (S.f a)) ((E.fiber a).map T.f) := by
    apply E.fiber_perm _ ((E.nd _).map T.inj)
    intro b
    obtain ⟨c,rfl⟩ := onto b
    rw [h]
    constructor
    · intro hc
      obtain ⟨d,hd,e⟩ := List.mem_map.mp hc
      cases T.inj e
      rw [E.mem.mp hd]
    exact fun e => List.mem_map.mpr ⟨c,E.mem.mpr (S.inj e),rfl⟩
  obtain ⟨u,rfl⟩ := exists_word g
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [word_cons,map_mul,map_mul,map_mul S.hom,map_mul,ih,S.gen_hom,
      hom_gen,hom_gen,T.map_word,(perm a).eq]

end Expansion

end

end Trace
end OrientedLatticeShift
