import Definitions.Def_OrientedLatticeShift
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel

set_option autoImplicit false
open Set TopologicalSpace

namespace OrientedLatticeShift
namespace Grid

variable {d : ℕ}

/-- The integer sup metric. -/
def δ (g h : Lattice d) : ℕ := Finset.univ.sup fun i => (g i - h i).natAbs

theorem δ_le {g h : Lattice d} {r : ℕ} :
    δ g h ≤ r ↔ ∀ i, (g i - h i).natAbs ≤ r := by
  simp [δ, Finset.sup_le_iff]

@[simp] theorem δ_self (g : Lattice d) : δ g g = 0 := by simp [δ]
theorem δ_comm (g h : Lattice d) : δ g h = δ h g := by
  unfold δ
  congr 1
  funext i
  omega

theorem δ_triangle (g h k : Lattice d) : δ g k ≤ δ g h + δ h k := by
  apply δ_le.mpr
  intro i
  have e := δ_le.mp (le_refl (δ g h)) i
  have f := δ_le.mp (le_refl (δ h k)) i
  omega

@[simp] theorem δ_add (g h k : Lattice d) : δ (g + k) (h + k) = δ g h := by
  simp [δ]

@[simp] theorem δ_sub (g h : Lattice d) : δ (g - h) 0 = δ g h := by
  simp [δ]

@[simp] theorem δ_zero_sub (g h : Lattice d) : δ 0 (g - h) = δ g h := by
  rw [δ_comm,δ_sub]

abbrev Ball (d r : ℕ) := {g : Lattice d // δ g 0 ≤ r}

instance ballFinite (r : ℕ) : Finite (Ball d r) := by
  let f : Ball d r → Fin d → Fin (2*r+1) := fun v i =>
    ⟨(v.val i + r).toNat, by
      have hi := δ_le.mp v.property i
      rw [Pi.zero_apply] at hi
      omega⟩
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  funext i
  have hg := δ_le.mp g.property i
  have hh := δ_le.mp h.property i
  have e : (g.val i + r).toNat = (h.val i + r).toNat := congrArg Fin.val (congrFun he i)
  rw [Pi.zero_apply] at hg hh
  omega

theorem δ_neg (g : Lattice d) : δ (-g) 0 = δ g 0 := by simp [δ]

theorem δ_plus (g h : Lattice d) : δ (g+h) 0 ≤ δ g 0 + δ h 0 := by
  have e := δ_triangle (g+h) h 0
  rw [show δ (g+h) h = δ g 0 by simpa using δ_add g 0 h] at e
  exact e

end Grid
end OrientedLatticeShift
