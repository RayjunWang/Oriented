import OrientedShift.Survey
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Finset.Max

/-! Patching local charts. Conflicts may be resolved on entire components
because they never escape the ball in which the palettes have a common bound. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Survey
open Leg


open Grid Relation Set Filter
open scoped Topology
namespace Atlas

variable {d M : ℕ} {χ : Lattice d →+ ℤ} (A : Atlas χ M)

def peek (x : FreePart d) (g : Lattice d) : Fin 8 := A.chart (translate g x) (-χ g)

def Fail (x : FreePart d) (i : Fin d) :=
  ∃ g h : Ball d 2, ¬ T8 (A.peek x g.val) (A.peek (translate (basis i) x) h.val)

def Edge (x : FreePart d) (u v : Lattice d) :=
  ∃ i, v = u + basis i ∧ A.Fail (translate u x) i

def cluster (x : FreePart d) : Set (Lattice d) :=
  {v | ReflTransGen (Undir (A.Edge x)) 0 v}

variable {A} {x : FreePart d} {u v : Lattice d}

theorem unit (i : Fin d) : δ (basis i) 0 ≤ 1 := by
  apply δ_le.mpr
  intro j
  simp only [basis,Pi.zero_apply,sub_zero]
  split <;> decide

theorem short (e : A.Edge x u v) : δ u v ≤ 1 := by
  obtain ⟨i,rfl,_⟩ := e
  rw [δ_comm,add_comm u,show δ (basis i + u) u = δ (basis i) 0 by simpa using δ_add (basis i) 0 u]
  exact unit i

theorem visible {a : Room χ M}
    (co : ∀ g, δ g 0 ≤ 5 → ∀ t, A.chart (translate g x) (t-χ g) ∈ a.opts t)
    (b : δ u 0 ≤ 3) (g : Ball d 2) :
    A.peek (translate u x) g.val ∈ a.opts (0+χ u) := by
  rw [peek,tr_add]
  have r := δ_plus g.val u
  have t := co (g.val+u) (by have := g.property; omega) (0+χ u)
  rwa [map_add,show (0:ℤ)+χ u-(χ g.val+χ u) = -χ g.val by abel] at t

theorem problem {a : Room χ M}
    (co : ∀ g, δ g 0 ≤ 5 → ∀ t, A.chart (translate g x) (t-χ g) ∈ a.opts t)
    (b : δ u 0 ≤ 3) (c : δ v 0 ≤ 3) (e : A.Edge x u v) : Trouble χ a.opts 0 u v := by
  obtain ⟨i,rfl,g,h,hf⟩ := e
  rw [tr_add,add_comm (basis i)] at hf
  exact ⟨⟨i,rfl⟩,_,visible co b g,_,visible co c h,hf⟩

theorem bounded (e : v ∈ A.cluster x) : δ v 0 ≤ 2 := by
  obtain ⟨a,co⟩ := A.common x
  apply a.safe 0
  change ReflTransGen _ _ _ at e
  induction e with
  | refl => exact .refl
  | @tail u v _ h ih =>
    have b := a.safe _ _ _ ih
    have t : δ v u ≤ 1 := h.elim (fun e => by rw [δ_comm]; exact short e) short
    have c : δ v 0 ≤ 3 := by have := δ_triangle v u 0; omega
    exact ih.tail (h.imp (problem co (by omega) c) (problem co c (by omega)))

theorem shift_edge {b : Lattice d} (e : A.Edge (translate b x) u v) :
    A.Edge x (u+b) (v+b) := by
  obtain ⟨i,rfl,h⟩ := e
  rw [tr_add] at h
  exact ⟨i,by abel,h⟩

theorem shift_cluster {b : Lattice d} (h : Undir (A.Edge x) 0 b)
    (e : v ∈ A.cluster (translate b x)) : v+b ∈ A.cluster x := by
  have f : ReflTransGen (Undir (A.Edge x)) (0+b) (v+b) :=
    ReflTransGen.lift (· + b) (fun _ _ => Or.imp shift_edge shift_edge) _ _ e
  rw [zero_add] at f
  exact f.head h

theorem shift_back {b : Lattice d} (h : Undir (A.Edge x) 0 b)
    (e : v ∈ A.cluster x) : v + -b ∈ A.cluster (translate b x) := by
  apply shift_cluster
  · have g : Undir (A.Edge (translate b x)) (b + -b) (0 + -b) := by
      have t : Undir (A.Edge (translate (-b) (translate b x))) b 0 := by
        rw [tr_add,neg_add_cancel,tr_zero]
        exact Or.symm h
      exact t.imp shift_edge shift_edge
    rwa [add_neg_cancel,zero_add] at g
  rwa [tr_add,neg_add_cancel,tr_zero]

theorem first (A : Atlas χ M) (x : FreePart d) :
    ∃ u ∈ A.cluster x, ∀ v ∈ A.cluster x, toLex u ≤ toLex v := by
  classical
  let := Fintype.ofFinite (Ball d 2)
  let s := Finset.univ.filter (fun g : Ball d 2 => g.val ∈ A.cluster x)
  have ne : s.Nonempty :=
    ⟨⟨0,by simp⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ReflTransGen.refl⟩⟩
  obtain ⟨g,h,k⟩ := Finset.exists_min_image s (fun g => toLex g.val) ne
  exact ⟨g.val,(Finset.mem_filter.mp h).2,fun v e =>
    k ⟨v,bounded e⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)⟩

def owner (A : Atlas χ M) (x : FreePart d) := (first A x).choose
theorem own (A : Atlas χ M) (x : FreePart d) : A.owner x ∈ A.cluster x :=
  (first A x).choose_spec.1
theorem least (h : v ∈ A.cluster x) : toLex (A.owner x) ≤ toLex v :=
  (first A x).choose_spec.2 v h

theorem agree {b : Lattice d} (h : Undir (A.Edge x) 0 b) :
    A.owner (translate b x) + b = A.owner x := by
  apply toLex.injective
  apply le_antisymm _ (least (shift_cluster h (own _ _)))
  have e := add_le_add_left (least (shift_back h (own A x))) (toLex b)
  rwa [← toLex_add,← toLex_add,add_assoc,neg_add_cancel,add_zero] at e

theorem unchanged {y : FreePart d}
    (h : ∀ g : Ball d 5, A.chart (translate g.val x) = A.chart (translate g.val y))
    (p : δ u 0 ≤ 2) (q : δ v 0 ≤ 2) (e : A.Edge x u v) : A.Edge y u v := by
  have r (z : Lattice d) (t : δ z 0 ≤ 2) (g : Ball d 2) :
      A.peek (translate z x) g.val = A.peek (translate z y) g.val := by
    rw [peek,peek,tr_add,tr_add]
    have d' : δ (g.val + z) 0 ≤ 5 := by
      have := g.property
      have := δ_plus g.val z
      omega
    exact congrFun (h ⟨_,d'⟩) _
  obtain ⟨i,rfl,g,k,hf⟩ := e
  refine ⟨i,rfl,g,k,?_⟩
  rw [tr_add,add_comm (basis i),r _ p g,r _ q k] at hf
  rwa [tr_add,add_comm (basis i)]

theorem near_subset {y : FreePart d}
    (h : ∀ g : Ball d 5, A.chart (translate g.val x) = A.chart (translate g.val y)) :
    A.cluster x ⊆ A.cluster y := by
  intro w e
  change ReflTransGen _ _ _ at e ⊢
  induction e with
  | refl => exact .refl
  | @tail u v f t ih =>
    have p := bounded (A := A) (x := x) f
    have q := bounded (A := A) (x := x) (f.tail t)
    exact ih.tail (t.imp (unchanged h p q) (unchanged h q p))

def color (A : Atlas χ M) (x : FreePart d) := A.peek x (A.owner x)

theorem continuous (A : Atlas χ M) : Continuous A.color := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have k : ∀ᶠ y in 𝓝 x, ∀ g : Ball d 5,
      A.chart (translate g.val y) = A.chart (translate g.val x) :=
    eventually_all.mpr fun g =>
      (IsLocallyConstant.iff_eventually_eq _).mp (lc_shift A.lc g.val) x
  filter_upwards [k] with y h
  have e : A.owner y = A.owner x :=
    toLex.injective (le_antisymm (least (near_subset (fun g => (h g).symm) (own _ _)))
      (least (near_subset h (own _ _))))
  rw [color,color,e,peek,peek]
  exact congrFun (h ⟨_,(bounded (own A x)).trans (by decide)⟩) _

theorem good (A : Atlas χ M) (x : FreePart d) (i : Fin d) :
    T8 (A.color x) (A.color (translate (basis i) x)) := by
  by_cases h : A.Fail x i
  · have e : A.Edge x 0 (basis i) := ⟨i,(zero_add _).symm,by rwa [tr_zero]⟩
    have k := agree (Or.inl e : Undir (A.Edge x) 0 (basis i))
    rw [color,color,peek,peek,tr_add,k]
    have z : -χ (A.owner (translate (basis i) x)) = -χ (A.owner x) + χ (basis i) := by
      rw [← k,map_add]
      abel
    rw [z]
    exact A.legal _ _ _
  by_contra no
  exact h ⟨⟨_,bounded (own A x)⟩,⟨_,bounded (own A (translate (basis i) x))⟩,no⟩

theorem transfer [NeZero M] {v : Room χ M} {p : Leg (Room χ M)}
    (c : (Room.clock χ M).Closes v p M) : ContinuousTo d T8 := by
  obtain ⟨A⟩ := charts c
  refine ⟨A.color,A.continuous,?_⟩
  rintro x _ ⟨i,rfl⟩
  exact A.good x i

end Atlas
end Survey

end
end Circuit
end OrientedLatticeShift
