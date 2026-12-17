import OrientedShift.Blocks
import Mathlib.Data.Finset.Basic

/-! Joining finitely many marker layers. We use weights in the unit interval,
with maximum one. The value is defined on the entire cube, and a label at
weight zero has no effect. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg


variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] {m L : ℕ}
  {A : Wheel X} {B : Wheel Y} {S : Finset ι}

theorem Wheel.Period.same (h : A.Period L) {a b : ℕ} (e : a % L = b % L) :
    A.act a = A.act b := (h.mod a).symm.trans ((congrArg A.act e).trans (h.mod b))

theorem Wheel.Period.rev (h : A.Period L) (hl : 0 < L) (n : ℕ) (x : X) :
    A.act n (A.act (n*(L-1)) x) = x := by
  rw [← A.at_add,Nat.add_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hl,
    (h.mul n).back]

theorem Wheel.Period.rev_add (h : A.Period L) (hl : 0 < L) (a n : ℕ) (x : X) :
    A.act ((a+n)*(L-1)) (A.act n x) = A.act (a*(L-1)) x := by
  rw [Nat.add_mul,A.at_add,← A.at_add (n*(L-1)) n,Nat.add_comm (n*(L-1)),
    A.at_add n,h.rev hl]

structure Blend (A : Wheel X) (L : ℕ) (S : Finset ι)
    (F : (ι → ℕ) → C((ι → I),X)) : Prop where
  ignore : ∀ a b w, (∀ i, w i ≠ 0 → a i % L = b i % L) → F a w = F b w
  shift : ∀ a w, (∃ i ∈ S, w i = 1) → ∀ n, F (fun i => a i+n) w = A.act n (F a w)

namespace Blend

variable {F : (ι → ℕ) → C((ι → I),Y)} {f : C(Y,X)} {z : X}

def addLayer (A : Wheel X) (B : Wheel Y) (L : ℕ) (i : ι)
    (H : f.Homotopy (ContinuousMap.const Y z)) (F : (ι → ℕ) → C((ι → I),Y)) (a : ι → ℕ) :
    C((ι → I),X) :=
  ⟨fun w => A.act (a i) (H (w i,B.act (a i*(L-1)) (F a w))),
    (A.act (a i)).continuous.comp (H.continuous.comp ((continuous_apply i).prodMk
      ((B.act (a i*(L-1))).continuous.comp (F a).continuous)))⟩

theorem add_zero (h : B.Period L) (l : 0 < L) (e : B.Equivariant A f)
    (H : f.Homotopy (ContinuousMap.const Y z))
    (i : ι) (a : ι → ℕ) (w : ι → I) (hw : w i = 0) :
    addLayer A B L i H F a w = f (F a w) := by
  simp only [addLayer,ContinuousMap.coe_mk,hw,H.apply_zero]
  rw [← e _ _,h.rev l]

theorem add_one (A : Wheel X) (B : Wheel Y) (H : f.Homotopy (ContinuousMap.const Y z))
    (i : ι) (a : ι → ℕ) (w : ι → I) (hw : w i = 1) :
    addLayer A B L i H F a w = A.act (a i) z := by
  simp [addLayer,hw]

theorem extra [DecidableEq ι] (h : Blend B L S F) (l : 0 < L)
    (p : A.Period L) (q : B.Period L) (e : B.Equivariant A f)
    (i : ι) (H : f.Homotopy (ContinuousMap.const Y z)) :
    Blend A L (insert i S) (addLayer A B L i H F) where
  ignore a b w k := by
    by_cases t : w i = 0
    · rw [add_zero q l e H _ _ _ t,add_zero q l e H _ _ _ t,h.ignore a b w k]
    have eq := k i t
    have r : (a i*(L-1)) % L = (b i*(L-1)) % L := by
      rw [Nat.mul_mod,Nat.mul_mod (b i),eq]
    simp only [addLayer,ContinuousMap.coe_mk,p.same eq,q.same r,h.ignore a b w k]
  shift a w good n := by
    by_cases t : w i = 1
    · rw [add_one A B H _ _ _ t,add_one A B H _ _ _ t,Nat.add_comm (a i) n,A.at_add]
    have r : ∃ j ∈ S, w j = 1 := by
      obtain ⟨j,hj,l⟩ := good
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction),l⟩
    simp only [addLayer,ContinuousMap.coe_mk,h.shift a w r n,q.rev_add l]
    rw [Nat.add_comm (a i) n,A.at_add]

end Blend

/-- The number of layers is arbitrary and is fixed before the marker scale. -/
theorem mix_layers (S : Finset ι) [NeZero m] {x : X} {p : Leg X}
    (h : A.Period m) (c : A.Closes x p m) :
    ∃ L : ℕ, 0 < L ∧ m ∣ L ∧ ∃ F, Blend A L S F := by
  classical
  induction S using Finset.induction_on generalizing X m with
  | empty =>
    refine ⟨m,NeZero.pos m,dvd_refl _,fun _ => ContinuousMap.const _ x,?_,?_⟩
    · intros; rfl
    · intro _ _ k; simp at k
  | @insert i S _ ih =>
    obtain ⟨v,q,b⟩ := Rotor.raised c h
    obtain ⟨L,l,k,F,a⟩ := ih (Rotor.large_period h x) b
    have d : m ∣ L := (dvd_mul_right m m).trans k
    exact ⟨L,l,d,_,a.extra l (h.dvd d) ((Rotor.large_period h x).dvd k)
      (Rotor.projects h x) i (Fan.cone _ 0).symm⟩

end
end Circuit
end OrientedLatticeShift
