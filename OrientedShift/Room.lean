import OrientedShift.Blend
import OrientedShift.Markers
import Mathlib.Logic.Relation

/-! The space of local choices. A point records the allowed colors at
each phase, has a legal selection, and has bounded connected components
of edges on which arbitrary choices might conflict. The topology is the
lower topology for pointwise inclusion. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg


open Set Filter Grid Relation
open scoped Topology

variable {d M : ℕ} {χ : Lattice d →+ ℤ}

abbrev Options := ℤ → Set (Fin 8)

def Follows (χ : Lattice d →+ ℤ) (S : Options) (f : ℤ → Fin 8) : Prop :=
  (∀ t, f t ∈ S t) ∧ ∀ t i, T8 (f t) (f (t + χ (basis i)))

def Trouble (χ : Lattice d →+ ℤ) (S : Options) (t : ℤ) (u v : Lattice d) : Prop :=
  (∃ i, v = u + basis i) ∧
    ∃ a ∈ S (t + χ u), ∃ b ∈ S (t + χ v), ¬T8 a b

def Undir {V : Type} (R : V → V → Prop) (u v : V) := R u v ∨ R v u

def Safe (χ : Lattice d →+ ℤ) (S : Options) : Prop :=
  ∀ t u v, ReflTransGen (Undir (Trouble χ S t)) u v → δ v u ≤ 2

theorem safe_clear {S : Options} (h : ∀ t i a b, a ∈ S t → b ∈ S (t+χ (basis i)) → T8 a b) :
    Safe χ S := by
  have none (t : ℤ) (u v : Lattice d) : ¬Trouble χ S t u v := by
    rintro ⟨⟨i,rfl⟩,a,ha,b,hb,hn⟩
    rw [map_add,← add_assoc] at hb
    exact hn (h _ i _ _ ha hb)
  intro t u v e
  rcases e.cases_tail with rfl|⟨w,_,f⟩
  · simp
  exact (f.elim (none _ _ _) (none _ _ _)).elim

structure Room (χ : Lattice d →+ ℤ) (M : ℕ) where
  opts : Options
  per : ∀ t, opts (t+M) = opts t
  possible : ∃ f, Follows χ opts f
  safe : Safe χ opts

namespace Room
variable {a b c : Room χ M}

@[ext] theorem ext (e : ∀ t, a.opts t = b.opts t) : a = b := by
  cases a; cases b; congr; exact funext e

instance : LE (Room χ M) := ⟨fun a b => ∀ t, a.opts t ⊆ b.opts t⟩

theorem le_iff : a ≤ b ↔ ∀ t, a.opts t ⊆ b.opts t := Iff.rfl

instance : PartialOrder (Room χ M) where
  le_refl a _ := Set.Subset.rfl
  le_trans _ _ _ h k t := (h t).trans (k t)
  le_antisymm a b h k := ext (fun t => Set.Subset.antisymm (h t) (k t))

instance : TopologicalSpace (Room χ M) where
  IsOpen U := ∀ a ∈ U, ∀ b, b ≤ a → b ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter U V h k a ha b hb := ⟨h a ha.1 b hb,k a ha.2 b hb⟩
  isOpen_sUnion W h a ha b hb := by
    obtain ⟨s,hs,k⟩ := Set.mem_sUnion.mp ha
    exact Set.mem_sUnion.mpr ⟨s,hs,h s hs a k b hb⟩

theorem zone (a : Room χ M) : IsOpen {b | b ≤ a} := fun _ h _ k => le_trans k h

theorem cont {Y : Type} [TopologicalSpace Y] {f : Y → Room χ M}
    (h : ∀ y, ∀ᶠ z in 𝓝 y, f z ≤ f y) : Continuous f := by
  apply continuous_def.mpr
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact (h y).mono (fun z hz => hu (f y) hy (f z) hz)

theorem below {Y : Type} [TopologicalSpace Y] {f : Y → Room χ M} (h : Continuous f) (y : Y) :
    ∀ᶠ z in 𝓝 y, f z ≤ f y :=
  ((zone (f y)).preimage h).mem_nhds (show y ∈ f ⁻¹' {b | b ≤ f y} from le_refl (f y))

def slide (n : ℕ) (a : Room χ M) : Room χ M where
  opts t := a.opts (t+n)
  per t := by rw [add_right_comm,a.per]
  possible := by
    obtain ⟨f,hs,h⟩ := a.possible
    exact ⟨fun t => f (t+n),fun _ => hs _,fun t i => by dsimp only; rw [add_right_comm]; exact h _ _⟩
  safe := by
    intro t u v e
    apply a.safe (t+n) u v
    have k (s w : Lattice d) (h : Trouble χ (fun r => a.opts (r+n)) t s w) :
        Trouble χ a.opts (t+n) s w := by
      simpa only [Trouble,add_right_comm t _ (n : ℤ)] using h
    exact ReflTransGen.mono (fun _ _ => Or.imp (k _ _) (k _ _)) _ _ e

theorem slide_mono (n : ℕ) (e : a ≤ b) : slide n a ≤ slide n b := fun _ => e _

def clock (χ : Lattice d →+ ℤ) (M : ℕ) : Wheel (Room χ M) where
  act n := ⟨slide n,cont fun a => (below continuous_id a).mono fun _ e => slide_mono n e⟩
  zero := by
    apply ContinuousMap.ext; intro a; apply ext; intro t
    change a.opts (t+↑(0:ℕ)) = a.opts t
    simp
  add n k := by
    apply ContinuousMap.ext; intro a; apply ext; intro t
    change a.opts (t+↑(n+k)) = a.opts (t+n+k)
    rw [Nat.cast_add,add_assoc]

theorem period (χ : Lattice d →+ ℤ) (M : ℕ) : (clock χ M).Period M := by
  apply ContinuousMap.ext
  intro a
  exact ext a.per

def choose (a : Room χ M) : ℤ → Fin 8 := a.possible.choose

theorem allowed (a : Room χ M) (t : ℤ) : a.choose t ∈ a.opts t := a.possible.choose_spec.1 t

theorem follows (a : Room χ M) (t : ℤ) (i : Fin d) :
    T8 (a.choose t) (a.choose (t+χ (basis i))) := a.possible.choose_spec.2 _ _

end Room

end
end Circuit
end OrientedLatticeShift
