import OrientedShift.Motion
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.Hom.Basic

/-! Rotation and legal conjugation. If a twisted motion becomes trivial
after one period, its word part can be killed by changing the base state. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {L K X : Type} [Alphabet L] [Alphabet K] {a b : L} {u v : List L}
  {g h : G L} {x y : X}

structure Relabel (L K : Type) [Alphabet L] [Alphabet K] where
  f : L → K
  inv : ∀ a, f (bar a) = bar (f a)
  ind : ∀ {a b}, independent a b → independent (f a) (f b)

def Relabel.hom (T : Relabel L K) : G L →* G K :=
  lift (fun a => gen (T.f a)) ⟨by intro a; rw [T.inv,gen_bar],fun h => gen_swap (T.ind h)⟩

@[simp] theorem Relabel.gen_hom (T : Relabel L K) (a : L) : T.hom (gen a) = gen (T.f a) :=
  lift_gen _ _ _

theorem Relabel.map_word (T : Relabel L K) (u : List L) :
    T.hom (word u) = word (u.map T.f) := by
  induction u <;> simp [word_cons, *]

theorem Relabel.short (T : Relabel L K) (g : G L) : len (T.hom g) ≤ len g := by
  have h := len_le ((rep g).map T.f)
  rw [← T.map_word,word_rep,List.length_map] at h
  exact h

structure Rotation (L : Type) [Alphabet L] extends Relabel L L where
  inj : Function.Injective f
  reflect : ∀ {a b}, independent (f a) (f b) → independent a b

namespace Rotation
variable (T : Rotation L)

theorem map_first {s : L} (h : First s (u.map T.f)) :
    ∃ a, First a u ∧ T.f a = s := by
  induction u with
  | nil => exact (first_nil _ h).elim
  | cons a u ih =>
    rw [List.map_cons,first_cons] at h
    rcases h with h|⟨h,e⟩
    · exact ⟨a,first_cons_self _ _,h⟩
    obtain ⟨b,hb,rfl⟩ := ih e
    exact ⟨b,first_cons.mpr (.inr ⟨T.reflect h,hb⟩),rfl⟩

theorem first_map (h : First a u) : First (T.f a) (u.map T.f) := by
  induction u with
  | nil => exact (first_nil _ h).elim
  | cons b u ih =>
    rw [List.map_cons,first_cons]
    rcases first_cons.mp h with e|⟨k,l⟩
    · exact .inl (congrArg _ e)
    exact .inr ⟨T.ind k,ih l⟩

theorem map_red (h : Reduced u) : Reduced (u.map T.f) := by
  induction u with
  | nil => exact red_nil
  | cons a u ih =>
    obtain ⟨hu,f⟩ := red_cons.mp h
    refine red_cons.mpr ⟨ih hu,?_⟩
    rw [← T.inv]
    intro e
    obtain ⟨b,hb,k⟩ := T.map_first e
    exact f (T.inj k ▸ hb)

theorem length_eq (g : G L) : len (T.hom g) = len g := by
  have h := (T.map_red (rep_red g)).length_eq
  rw [← T.map_word,word_rep,List.length_map] at h
  exact h

variable {M : Motion L X}

def Covers (M : Motion L X) (R : X → X) : Prop :=
  ∀ {a x y}, M.step a x y → M.step (T.f a) (R x) (R y)

theorem run {R : X → X} (e : T.Covers M R) (h : Run M u x y) :
    Run M (u.map T.f) (R x) (R y) := by
  induction u generalizing x with
  | nil => exact congrArg R (run_nil.mp h)
  | cons a u ih =>
    obtain ⟨z,k,l⟩ := run_cons.mp h
    exact run_cons.mpr ⟨R z,e k,ih l⟩

theorem legal {R : X → X} (e : T.Covers M R) (h : Legal M g x y) :
    Legal M (T.hom g) (R x) (R y) := by
  simpa only [← T.map_word,word_rep] using (T.run e (show Run M (rep g) x y from h)).legal
end Rotation

/-- Repeated multiplication with the second factor rotated. -/
def twisted {H : Type} [Group H] (f : H →* H) (g : H) : ℕ → H
  | 0 => 1
  | n+1 => g * f (twisted f g n)

theorem twisted_conj {H : Type} [Group H] (f : H →* H) (g z : H) (n : ℕ) :
    twisted f (z⁻¹*g*f z) n = z⁻¹*twisted f g n*f^[n] z := by
  induction n with
  | zero => simp [twisted]
  | succ n ih =>
    rw [twisted,twisted,ih,map_mul,map_mul,map_inv,Function.iterate_succ_apply']
    simp [mul_assoc]

def tower (T : Rotation L) (u : List L) : ℕ → List L
  | 0 => []
  | n+1 => u ++ (tower T u n).map T.f

theorem word_tower (T : Rotation L) (u : List L) (n : ℕ) :
    word (tower T u n) = twisted T.hom (word u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,word_append,← T.map_word,ih,twisted]

inductive Raise (T : Rotation L) (u : List L) (a : L) : L → Prop
  | start : Raise T u a a
  | next {b : L} (h : Raise T u a b) (e : Clear (T.f b) u) : Raise T u a (T.f b)

variable {T : Rotation L} {M : Motion L X} {R : X → X}

theorem Raise.iter (h : Raise T u a b) : ∃ n, T.f^[n] a = b := by
  induction h with
  | start => exact ⟨0,rfl⟩
  | next _ _ ih =>
    obtain ⟨n,e⟩ := ih
    exact ⟨n+1,by rw [Function.iterate_succ_apply',e]⟩

theorem tower_hit {n : ℕ} (h : First a (tower T u n)) :
    ∃ b, First b u ∧ Raise T u b a := by
  induction n generalizing a with
  | zero => exact (first_nil _ h).elim
  | succ n ih =>
    rcases first_append.mp h with k|⟨e,k⟩
    · exact ⟨a,k,.start⟩
    obtain ⟨c,hc,rfl⟩ := T.map_first k
    obtain ⟨b,hb,l⟩ := ih hc
    exact ⟨b,hb,l.next e⟩

theorem Raise.slide (h : Raise T u a b) (e : T.Covers M R)
    (p : Run M u x (R x)) (l : Shuffle u (a::v)) :
    ∃ (z : G L) (y : X), Legal M z x y ∧ Run M (b::v) y (R y) ∧
      z⁻¹ * word u * T.hom z = word (b::v) := by
  induction h with
  | start => exact ⟨1,x,by simp,p.shuffle l,by simp [l.eq]⟩
  | @next b h k ih =>
    obtain ⟨z,y,hz,hy,he⟩ := ih
    obtain ⟨s,f,r⟩ := run_cons.mp hy
    have hv : Clear (T.f b) v := (clear_cons.mp (l.clear.mp k)).2
    have sw : Shuffle (v++[T.f b]) (T.f b::v) := by
      simpa using Shuffle.slide hv []
    refine ⟨z*gen b,s,hz.mul (legal_gen.mpr f),
      (r.append (run_one.mpr (e f))).shuffle sw,?_⟩
    calc
      _ = (gen b)⁻¹ * (z⁻¹ * word u * T.hom z) * gen (T.f b) := by
        rw [mul_inv_rev,map_mul,T.gen_hom]; simp only [mul_assoc]
      _ = word (v++[T.f b]) := by
        rw [he,word_cons,inv_mul_cancel_left,word_append]; rfl
      _ = _ := sw.eq

def Minimum (T : Rotation L) (M : Motion L X) (g : G L) (x : X) :=
  ∀ (z : G L) (y : X), Legal M z x y → len g ≤ len (z⁻¹*g*T.hom z)

theorem descent (e : T.Covers M R) (p : Run M u x (R x)) (red : Reduced u)
    (mn : Minimum T M (word u) x) (l : Shuffle u (a::(v++[b])))
    {c : L} (h : Raise T u a c) (f : T.f c = bar b) : False := by
  obtain ⟨z,y,hz,hy,he⟩ := h.slide e p l
  obtain ⟨s,hs,_⟩ := run_cons.mp hy
  have le := mn (z*gen c) s (hz.mul (legal_gen.mpr hs))
  have eq : (z*gen c)⁻¹ * word u * T.hom (z*gen c) = word v := by
    calc
      _ = (gen c)⁻¹ * (z⁻¹ * word u * T.hom z) * gen (T.f c) := by
        rw [mul_inv_rev,map_mul,T.gen_hom]; simp only [mul_assoc]
      _ = _ := by
        rw [he,word_cons,inv_mul_cancel_left,word_append,f,gen_bar]
        exact mul_inv_cancel_right _ _
  rw [eq,red.length_eq,l.len,List.length_cons,List.length_append] at le
  have := len_le v
  omega

/-- Rotation preserves a generator's sign. -/
def NoFlip (T : Rotation L) := ∀ (a : L) (k : ℕ), T.f^[k] a ≠ bar a

theorem tower_reduced (e : T.Covers M R) (nf : NoFlip T) (p : Run M u x (R x))
    (red : Reduced u) (mn : Minimum T M (word u) x) (n : ℕ) :
    Reduced (tower T u n) := by
  induction n with
  | zero => exact red_nil
  | succ n ih =>
    rw [tower,reduced_join]
    refine ⟨red,T.map_red ih,?_⟩
    intro b hb hh
    obtain ⟨c,hc,f⟩ := T.map_first hh
    obtain ⟨a,ha,h⟩ := tower_hit hc
    have ne : a ≠ b := by
      rintro rfl
      obtain ⟨k,hk⟩ := h.iter
      exact nf a (k+1) (by rw [Function.iterate_succ_apply',hk,f])
    obtain ⟨v,l⟩ := expose_ends ha hb ne
    exact descent e p red mn l h f

theorem choose_minimum (T : Rotation L) (M : Motion L X) (g : G L) (x : X) :
    ∃ (z : G L) (y : X), Legal M z x y ∧ Minimum T M (z⁻¹*g*T.hom z) y := by
  classical
  let P (n : ℕ) := ∃ (z : G L) (y : X), Legal M z x y ∧ len (z⁻¹*g*T.hom z) = n
  have hex : ∃ n, P n := ⟨len g,1,x,by simp,by simp⟩
  obtain ⟨z,y,hz,he⟩ := Nat.find_spec hex
  refine ⟨z,y,hz,?_⟩
  intro q b hq
  rw [he]
  exact Nat.find_min' hex ⟨z*q,b,hz.mul hq,by rw [mul_inv_rev,map_mul]; simp [mul_assoc]⟩

theorem straighten {N : ℕ} (hN : 0 < N) (e : T.Covers M R) (nf : NoFlip T)
    (per : ∀ z : G L, T.hom^[N] z = z) (p : Legal M g x (R x))
    (tors : twisted T.hom g N = 1) :
    ∃ (z : G L) (y : X), Legal M z x y ∧ z⁻¹*g*T.hom z = 1 ∧ y = R y := by
  obtain ⟨z,y,hz,mn⟩ := choose_minimum T M g x
  let k := z⁻¹*g*T.hom z
  have pk : Legal M k y (R y) := (hz.inv.mul p).mul (T.legal e hz)
  have ek : twisted T.hom k N = 1 := by
    unfold k
    rw [twisted_conj,tors,per]; simp
  have mr : Minimum T M (word (rep k)) y := by rw [word_rep]; exact mn
  have red := tower_reduced e nf pk (rep_red k) mr N
  have l := red.length_eq
  rw [word_tower,word_rep,ek,len_one] at l
  have hk : k = 1 := by
    cases N with
    | zero => contradiction
    | succ n =>
      rw [tower,List.length_append] at l
      have r : rep k = [] := List.length_eq_zero_iff.mp (by omega)
      rw [← word_rep k,r,word_nil]
  refine ⟨z,y,hz,hk,?_⟩
  rw [hk] at pk
  exact legal_one.mp pk

end

end Trace
end OrientedLatticeShift
