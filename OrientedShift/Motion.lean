import OrientedShift.Normal
import Mathlib.Data.Nat.Find

/-! Partial actions by reversible moves, and cyclic reduction at
states where the words in question can actually be performed. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {L X : Type} [Alphabet L] {a b : L} {u v w : List L} {x y z : X} {g h : G L}

structure Motion (L X : Type) [Alphabet L] where
  step : L → X → X → Prop
  rev : ∀ {a x y}, step a x y → step (bar a) y x
  det : ∀ {a x y z}, step a x y → step a x z → y = z
  square : ∀ {a b x y z}, independent a b → step a x y → step b y z →
    ∃ t, step b x t ∧ step a t z

variable {M : Motion L X}

def Run (M : Motion L X) : List L → X → X → Prop
  | [], x, y => x = y
  | a::u, x, y => ∃ z, M.step a x z ∧ Run M u z y

@[simp] theorem run_nil : Run M [] x y ↔ x = y := Iff.rfl

theorem run_cons : Run M (a::u) x y ↔ ∃ t, M.step a x t ∧ Run M u t y := Iff.rfl

@[simp] theorem run_one : Run M [a] x y ↔ M.step a x y := by simp [run_cons]

theorem run_append : Run M (u++v) x y ↔ ∃ t, Run M u x t ∧ Run M v t y := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append,run_cons,ih]
    constructor
    · rintro ⟨z,h,t,k,l⟩
      exact ⟨t,⟨z,h,k⟩,l⟩
    rintro ⟨t,⟨z,h,k⟩,l⟩
    exact ⟨z,h,t,k,l⟩

theorem Run.append (h : Run M u x y) (k : Run M v y z) : Run M (u++v) x z :=
  run_append.mpr ⟨y,h,k⟩

theorem Run.undo (h : Run M u x y) : Run M (back u) y x := by
  induction u generalizing x with
  | nil => exact (run_nil.mp h).symm
  | cons a u ih =>
    obtain ⟨t,e,f⟩ := run_cons.mp h
    rw [back_cons]
    exact (ih f).append (run_one.mpr (M.rev e))

theorem Run.det (h : Run M u x y) (k : Run M u x z) : y = z := by
  induction u generalizing x with
  | nil => exact (run_nil.mp h).symm.trans (run_nil.mp k)
  | cons a u ih =>
    obtain ⟨s,e,f⟩ := run_cons.mp h
    obtain ⟨t,l,p⟩ := run_cons.mp k
    cases M.det e l
    exact ih f p

theorem Run.shuffle (h : Run M u x y) (e : Shuffle u v) : Run M v x y := by
  induction e generalizing x with
  | nil => exact h
  | cons a _ ih =>
    obtain ⟨s,e,f⟩ := run_cons.mp h
    exact run_cons.mpr ⟨s,e,ih f⟩
  | swap e w =>
    obtain ⟨s,p,k⟩ := run_cons.mp h
    obtain ⟨t,q,l⟩ := run_cons.mp k
    obtain ⟨r,i,j⟩ := M.square e p q
    exact run_cons.mpr ⟨r,i,run_cons.mpr ⟨t,j,l⟩⟩
  | trans _ _ ih ik => exact ik (ih h)

theorem Run.shorten (h : Run M u x y) : Run M (normal u) x y := by
  induction u generalizing x with
  | nil => exact h
  | cons a u ih =>
    obtain ⟨s,p,k⟩ := run_cons.mp h
    rw [normal_cons]
    rcases push_cases a (normal u) with ⟨_,e⟩|e
    · rw [e]; exact run_cons.mpr ⟨s,p,ih k⟩
    obtain ⟨t,q,l⟩ := run_cons.mp ((ih k).shuffle e)
    cases M.det (M.rev p) q
    exact l

def Legal (M : Motion L X) (g : G L) (x y : X) : Prop := Run M (rep g) x y

theorem Run.legal (h : Run M u x y) : Legal M (word u) x y :=
  h.shorten.shuffle ((normal_red _).unique (rep_red _) ((rel_normal u).eq.symm.trans
    (word_rep _).symm))

theorem Legal.run (h : Legal M g x y) (e : word u = g) (r : Reduced u) : Run M u x y :=
  Run.shuffle h ((rep_red _).unique r ((word_rep _).trans e.symm))

theorem Legal.det (h : Legal M g x y) (k : Legal M g x z) : y = z := Run.det h k

@[simp] theorem legal_one : Legal M 1 x y ↔ x = y :=
  ⟨fun h => run_nil.mp (h.run rfl red_nil),fun h => (run_nil.mpr h).legal⟩

@[simp] theorem legal_gen : Legal M (gen a) x y ↔ M.step a x y :=
  ⟨fun h => run_one.mp (h.run rfl (by simp [red_cons,first_nil])),
   fun h => (run_one.mpr h).legal⟩

theorem Legal.mul (p : Legal M g x y) (q : Legal M h y z) : Legal M (g*h) x z := by
  simpa only [word_append,word_rep] using (Run.append p q).legal

theorem Legal.inv (p : Legal M g x y) : Legal M g⁻¹ y x := by
  simpa only [word_back,word_rep] using (Run.undo p).legal

theorem Legal.pow (p : Legal M g x x) (n : ℕ) : Legal M (g^n) x x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul p

/-- Plain concatenation powers, before imposing any group relations. -/
def copies {A : Type} (u : List A) : ℕ → List A
  | 0 => []
  | n+1 => u ++ copies u n

section
variable {A : Type} {p q : List A} {b : A}

@[simp] theorem copies_zero (p : List A) : copies p 0 = [] := rfl

theorem copies_succ (p : List A) (n : ℕ) : copies p (n+1) = p ++ copies p n := rfl

theorem copies_succ' (p : List A) (n : ℕ) : copies p (n+1) = copies p n ++ p := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies_succ _ (n+1),ih,← List.append_assoc,← copies_succ,ih]

@[simp] theorem copies_one (p : List A) : copies p 1 = p := by simp [copies_succ]

@[simp] theorem copies_len (p : List A) (n : ℕ) : (copies p n).length = p.length * n := by
  induction n <;> simp [copies, *,Nat.mul_succ,Nat.add_comm]

theorem copies_add (p : List A) (m n : ℕ) : copies p (m+n) = copies p m ++ copies p n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,copies_succ,ih,copies_succ,List.append_assoc]

theorem copies_mul (p : List A) (m n : ℕ) : copies p (m*n) = copies (copies p m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,copies_add,ih,copies_succ' _ n]

theorem mem_copies {n : ℕ} : b ∈ copies p n ↔ b ∈ p ∧ 0 < n := by
  induction n with
  | zero => simp
  | succ n ih => simp [copies_succ,ih]; tauto

theorem copies_reverse (p : List A) (n : ℕ) :
    (copies p n).reverse = copies p.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ,List.reverse_append,ih,copies_succ' _ n]

theorem copies_append_swap (p q : List A) (n : ℕ) :
    copies (p++q) n ++ p = p ++ copies (q++p) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [copies_succ,List.append_assoc,ih,copies_succ]
    simp [List.append_assoc]

end

@[simp] theorem word_copies (u : List L) (n : ℕ) : word (copies u n) = word u ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,word_append,ih,pow_succ']

theorem First.block (h : First a u) : ¬Clear a u := fun e => Alphabet.irrefl _ (e a h.mem)

theorem Last.block (h : Last a u) : ¬Clear a u := fun e => Alphabet.irrefl _ (e a h.mem)

theorem First.in_block {n : ℕ} (h : First a (copies u n)) : First a u := by
  cases n with
  | zero => exact (first_nil _ h).elim
  | succ n =>
    rcases first_append.mp h with e|⟨e,l⟩
    · exact e
    exact (Alphabet.irrefl a (e _ (mem_copies.mp l.mem).1)).elim

theorem Last.in_block {n : ℕ} (h : Last a (copies u n)) : Last a u := by
  unfold Last at *
  rw [copies_reverse] at h
  exact h.in_block

def Cyclic (u : List L) : Prop := Reduced (u++u)

theorem Cyclic.red (h : Cyclic u) : Reduced u := Reduced.left h

theorem Cyclic.snoc (h : Cyclic u) {n : ℕ} : Reduced (copies u n) := by
  induction n with
  | zero => exact red_nil
  | succ n ih =>
    rw [copies_succ,reduced_join]
    exact ⟨h.red,ih,fun a ha he => (reduced_join.mp h).2.2 a ha he.in_block⟩

theorem Cyclic.len_pow (h : Cyclic u) (n : ℕ) : len (word u ^ n) = u.length * n := by
  rw [← word_copies,h.snoc.length_eq,copies_len]

theorem Cyclic.rev (h : Cyclic u) : Cyclic (back u) := by
  rw [Cyclic,← back_append]
  exact Reduced.back_red h

theorem expose_ends (f : First a u) (l : Last b u) (e : a ≠ b) :
    ∃ v, Shuffle u (a::(v++[b])) := by
  obtain ⟨p,hp⟩ := f.expose
  rcases last_cons.mp ((hp.last _).mp l) with k|⟨_,k⟩
  · obtain ⟨v,hv⟩ := k.expose
    exact ⟨v,hp.trans (hv.cons _)⟩
  exact (e k).elim

theorem cyclic_or_shorten (h : Reduced u) :
    Cyclic u ∨ ∃ a v, Shuffle u (a::(v++[bar a])) := by
  by_cases e : Cyclic u
  · exact .inl e
  right
  have bad : ¬ ∀ a, Last a u → ¬ First (bar a) u := fun he =>
    e (reduced_join.mpr ⟨h,h,he⟩)
  obtain ⟨a,ha⟩ := not_forall.mp bad
  obtain ⟨l,f⟩ := Classical.not_imp.mp ha
  obtain ⟨v,hv⟩ := expose_ends (Classical.byContradiction f) l (Alphabet.ne a)
  exact ⟨bar a,v,by rw [Alphabet.inv_inv]; exact hv⟩

/-- The base point in cyclic reduction can be reached by legal moves. -/
theorem Legal.cyclic_reduction {g : G L} {x y : X} (p : Legal M g x y) :
    ∃ (z : G L) (t : X) (u : List L), Legal M z x t ∧ Cyclic u ∧
      word u = z⁻¹ * g * z := by
  rcases cyclic_or_shorten (rep_red g) with h|⟨a,v,e⟩
  · exact ⟨1,x,rep g,by simp,h,by simp⟩
  obtain ⟨s,f,r⟩ := run_cons.mp (Run.shuffle p e)
  obtain ⟨t,hv,_⟩ := run_append.mp r
  have hs : len (word v) < len g := by
    have ee := e.len
    simp only [List.length_cons,List.length_append,List.length_nil] at ee
    change len (word v) < (rep g).length
    have := len_le v
    omega
  obtain ⟨z,b,w,hz,hw,he⟩ := hv.legal.cyclic_reduction
  refine ⟨gen a*z,b,w,(legal_gen.mpr f).mul hz,hw,?_⟩
  have eg : g = gen a * (word v * (gen a)⁻¹) := by
    rw [← word_rep g,e.eq,word_cons,word_append,← gen_bar]
    rfl
  rw [he,eg,mul_inv_rev]
  simp only [mul_assoc,inv_mul_cancel_left]
termination_by len g

theorem conjugate_pow (g h : G L) (n : ℕ) :
    (h⁻¹*g*h)^n = h⁻¹*g^n*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    simp [mul_assoc]

theorem len_conjugate (g h : G L) : len (h⁻¹*g*h) ≤ 2*len h + len g := by
  have h₁ := len_mul (h⁻¹*g) h
  have h₂ := len_mul h⁻¹ g
  rw [len_inv] at h₂
  omega

theorem len_conjugate' (g h : G L) : len g ≤ 2*len h + len (h⁻¹*g*h) := by
  simpa [mul_assoc] using len_conjugate (h⁻¹*g*h) h⁻¹

/-- A quantitative form of stable length, avoiding limits. -/
def Speed (g : G L) (s : ℕ) := ∃ c : ℕ, ∀ n : ℕ,
  len (g^n) ≤ c + s*n ∧ s*n ≤ c + len (g^n)

theorem Cyclic.speed {vG : G L} (h : Cyclic u) (e : word u = vG⁻¹*g*vG) : Speed g u.length := by
  refine ⟨2*len vG,fun n => ?_⟩
  rw [← h.len_pow n,e,conjugate_pow]
  exact ⟨len_conjugate' _ _,len_conjugate _ _⟩

theorem Speed.pow {s : ℕ} (e : Speed g s) (q : ℕ) : Speed (g^q) (s*q) := by
  obtain ⟨c,h⟩ := e
  refine ⟨c,fun n => ?_⟩
  rw [← pow_mul,Nat.mul_assoc]
  exact h _

theorem Speed.inv {s : ℕ} (e : Speed g s) : Speed g⁻¹ s := by
  obtain ⟨c,h⟩ := e
  refine ⟨c,fun n => ?_⟩
  rw [inv_pow,len_inv]
  exact h n

theorem linear_bound {s t c : ℕ} (h : ∀ n : ℕ, s*n ≤ c + t*n) : s ≤ t := by
  by_contra hs
  have := Nat.mul_le_mul_right (c+1) (show t+1 ≤ s by omega)
  rw [Nat.add_mul,Nat.one_mul] at this
  have := h (c+1)
  omega

theorem Speed.upper {s t c : ℕ} (e : Speed g s)
    (hu : ∀ n : ℕ, len (g^n) ≤ c + t*n) : s ≤ t := by
  obtain ⟨b,h⟩ := e
  apply linear_bound (c := b+c)
  intro n
  exact Nat.le_trans (h n).2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (hu n) b)

theorem Speed.unique {s t : ℕ} (e : Speed g s) (f : Speed g t) : s = t := by
  obtain ⟨a,ha⟩ := e
  obtain ⟨b,hb⟩ := f
  exact Nat.le_antisymm (Speed.upper ⟨a,ha⟩ (fun n => (hb n).1))
    (Speed.upper ⟨b,hb⟩ (fun n => (ha n).1))

end

end Trace
end OrientedLatticeShift
