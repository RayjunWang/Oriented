import OrientedShift.Signals

set_option autoImplicit false
open OrientedLatticeShift

namespace OrientedLatticeShift
namespace Check

variable {d k : ℕ}

/-- Row-major bit matrices and vectors of four-bit entries. -/
def bit (A i : ℕ) : ℕ := (A >>> i) &&& 1

def arc (k A : ℕ) (a b : Fin k) : Prop := bit A (k * a.val + b.val) = 1

instance arcDec (k A : ℕ) : DecidableRel (arc k A) :=
  fun a b => inferInstanceAs (Decidable (bit A (k*a.val+b.val) = 1))

def weight (A : ℕ) (a b : Fin k) : ℕ := bit A (k * a.val + b.val)

def entry (A : ℕ) (a : Fin k) : ℕ := (A >>> (4 * a.val)) &&& 15

def No (d k A : ℕ) : Prop :=
  ∀ R : Fin k → Fin k → Prop, Oriented R → (∀ a b, R a b → arc k A a b) →
    ¬ContinuousTo d R

theorem exact_no {A : ℕ} (h : ¬ContinuousTo d (arc k A)) : No d k A := by
  rintro R _ hr ⟨c,hc,he⟩
  exact h ⟨c,hc,fun x y hxy => hr _ _ (he _ _ hxy)⟩

def EnergyOK (k A W r z m s u n : ℕ) : Prop :=
  Energy.Binary (arc k A) (weight W) ∧
  Energy.Clock (arc k A) (weight W) 0 (entry r) (entry z) m ∧
  Energy.Clock (arc k A) (weight W) 1 (entry s) (entry u) n

set_option synthInstance.maxSize 1024 in
instance energyDec (k A W r z m s u n : ℕ) :
    Decidable (EnergyOK k A W r z m s u n) := by
  unfold EnergyOK Energy.Binary Energy.Clock
  infer_instance

theorem fromEnergy {A : ℕ} (hd : 1 < d) (W r z m s u n : ℕ)
    (h : EnergyOK k A W r z m s u n) : No d k A := by
  apply exact_no
  apply Energy.block h.1 _ hd
  intro b hb
  rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
  · exact ⟨_,_,_,h.2.1⟩
  · exact ⟨_,_,_,h.2.2⟩

def flag (A : ℕ) (a b c : Fin k) : Bool :=
  bit A (k * (k * a.val + b.val) + c.val) == 1

def rank (P Q : ℕ) (v : Bool) (a b : Fin k) : ℕ :=
  ((if v then Q else P) >>> (4 * (k * a.val + b.val))) &&& 15

def SignalOK (k A M P Q : ℕ) : Prop :=
  Signals.Transport (arc k A) (flag M) ∧ Signals.Increasing (arc k A) (flag M) (rank P Q)

instance signalDec (k A M P Q : ℕ) : Decidable (SignalOK k A M P Q) := by
  unfold SignalOK Signals.Transport Signals.Increasing
  infer_instance

theorem fromSignal {A : ℕ} (hd : 1 < d) (M P Q : ℕ) (h : SignalOK k A M P Q) :
    No d k A :=
  exact_no (Signals.block h.1 h.2 hd)

theorem trim {A B : ℕ} (h : No d k B)
    (sub : ∀ x y, arc k A x y → (∃ z, arc k A z x) →
      (∃ z, arc k A y z) → arc k B x y) : No d k A := by
  rintro R ho hi ⟨c,hc,he⟩
  let T (x y : Fin k) := R x y ∧ arc k B x y
  apply h T ⟨fun _ e => ho.1 _ e.1,fun _ _ e f => ho.2 _ _ e.1 f.1⟩
    (fun _ _ e => e.2)
  refine ⟨c,hc,?_⟩
  rintro x y ⟨i,hy⟩
  have hxy := he x y ⟨i,hy⟩
  refine ⟨hxy,sub _ _ (hi _ _ hxy) ?_ ?_⟩
  · refine ⟨_,hi _ _ (he (translate (-(basis i)) x) x ⟨i,?_⟩)⟩
    apply Subtype.ext
    funext g
    simp [translate,shift]
  · exact ⟨_,hi _ _ (he y _ ⟨i,rfl⟩)⟩

/-- A step in the finite case split. Each branch removes one directed arc.
It may relabel vertices before continuing with the remaining cases. -/
def numbering (k p : ℕ) (i : Fin k) : Fin k :=
  ⟨entry p i % k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def Sub (k A x y B p : ℕ) : Prop :=
  (∀ a b, numbering k p a = numbering k p b → a = b) ∧
  (∀ a b, arc k A a b → ¬ (a.val = x ∧ b.val = y) →
    arc k B (numbering k p a) (numbering k p b))

instance subDec (k A x y B p : ℕ) : Decidable (Sub k A x y B p) := by
  unfold Sub
  infer_instance

theorem part {A x y B p : ℕ} (hs : Sub k A x y B p) (h : No d k B)
    {R : Fin k → Fin k → Prop} (ho : Oriented R) (hi : ∀ a b, R a b → arc k A a b)
    (hne : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)) : ¬ContinuousTo d R := by
  rintro ⟨c,hc,he⟩
  let f := numbering k p
  let T (i j : Fin k) := ∃ a b, R a b ∧ f a = i ∧ f b = j
  apply h T
  · constructor
    · rintro _ ⟨a,b,h,rfl,e⟩
      exact ho.1 _ ((hs.1 _ _ e) ▸ h)
    · rintro _ _ ⟨a,b,h,rfl,rfl⟩ ⟨s,t,l,e,e'⟩
      obtain rfl := hs.1 _ _ e
      obtain rfl := hs.1 _ _ e'
      exact ho.2 _ _ h l
  · rintro _ _ ⟨a,b,h,rfl,rfl⟩
    exact hs.2 _ _ (hi _ _ h) (hne _ _ h)
  · exact ⟨f ∘ c,(continuous_of_discreteTopology (f := f)).comp hc,
      fun u v huv => ⟨_,_,he u v huv,rfl,rfl⟩⟩

theorem branch {A B C : ℕ} (x y p q : ℕ) (hb : No d k B) (hc : No d k C)
    (hs : Sub k A x y B p ∧ Sub k A y x C q) : No d k A := by
  intro R ho hi
  by_cases he : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)
  · exact part hs.1 hb ho hi he
  push Not at he
  obtain ⟨a,b,h,rfl,rfl⟩ := he
  apply part hs.2 hc ho hi
  rintro s t e ⟨es,et⟩
  obtain rfl := Fin.ext es
  obtain rfl := Fin.ext et
  exact ho.2 _ _ h e

theorem pad {n : ℕ} (h : HasContinuous d k) (le : k ≤ n) :
    HasContinuous d n := by
  obtain ⟨R,ho,c,hc,he⟩ := h
  let f := Fin.castLE le
  have hi : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)
  let T (i j : Fin n) := ∃ a b, R a b ∧ f a = i ∧ f b = j
  refine ⟨T,?_,f ∘ c,(continuous_of_discreteTopology (f := f)).comp hc,
      fun u v huv => ⟨_,_,he u v huv,rfl,rfl⟩⟩
  constructor
  · rintro _ ⟨a,b,h,rfl,e⟩
    obtain rfl := hi e
    exact ho.1 _ h
  · rintro _ _ ⟨a,b,h,rfl,rfl⟩ ⟨s,t,l,e,e'⟩
    obtain rfl := hi e
    obtain rfl := hi e'
    exact ho.2 _ _ h l

theorem exclude {A n : ℕ} (h : No d n A)
    (full : ∀ a b : Fin n, a ≠ b → arc n A a b)
    (hc : HasContinuous d k) : n+1 ≤ k := by
  by_contra! hle
  obtain ⟨R,ho,he⟩ := pad hc (show k ≤ n by omega)
  apply h R ho _ he
  intro a b e
  apply full
  rintro rfl
  exact ho.1 _ e

end Check
end OrientedLatticeShift
