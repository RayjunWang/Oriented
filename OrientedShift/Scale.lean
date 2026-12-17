import OrientedShift.Room
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform bound for maps of cubes into the space of local choices.
The labels are discrete and can be chosen in advance for the entire ball. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg


open Set Grid Filter
open scoped Topology

variable {d M L r : ℕ} {χ : Lattice d →+ ℤ} {ι : Type}

def residue (L : ℕ) (z : ℤ) := (z % (L : ℤ)).toNat

theorem residue_val (l : 0 < L) (z : ℤ) : (residue L z : ℤ) = z % (L : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue_lt (l : 0 < L) (z : ℤ) : residue L z < L := by
  have e := residue_val l z
  have := Int.emod_lt_of_pos z (show (0:ℤ) < L by omega)
  omega

theorem residue_add (l : 0 < L) (u v : ℤ) :
    (residue L u + residue L v) % L = residue L (u+v) := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_add,residue_val l,residue_val l,residue_val l,← Int.add_emod]

theorem Room.congr_phase (a : Room χ M) (h : M ∣ L) (l : 0 < L) (t z : ℤ) :
    a.opts (t + residue L z) = a.opts (t+z) := by
  rw [residue_val l]
  have hp : Function.Periodic a.opts (M : ℤ) := a.per
  have e : (M : ℤ) ∣ z - z % L := by
    have hd : (M : ℤ) ∣ (L : ℤ) := by exact_mod_cast h
    rw [Int.emod_def,sub_sub_cancel]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨k,hk⟩ := e
  have q := hp.int_mul k (t + z % L)
  rw [Int.cast_id,mul_comm k,← hk,show t + z % (L:ℤ) + (z - z % L) = t+z by abel] at q
  exact q.symm

theorem small_scale [Fintype ι] (F : (ι → ℕ) → C((ι → I),Room χ M)) (L : ℕ) :
    ∃ R : ℕ, 5 ≤ R ∧ ∀ (w : ι → I) (a : ι → ℕ), (∀ i, a i < L) →
      ∃ u, ∀ w' : ι → I, (∀ i, dist (w' i) (w i) ≤ 5/(R : ℝ)) → F a w' ≤ u := by
  classical
  let V (w : ι → I) := ⋂ a : ι → Fin L, {z | F (fun i => (a i).val) z ≤ F (fun i => (a i).val) w}
  have o (w) : IsOpen (V w) :=
    isOpen_iInter_of_finite (fun a => (Room.zone _).preimage (F _).continuous)
  have c : (Set.univ : Set (ι → I)) ⊆ ⋃ w, V w :=
    fun w _ => mem_iUnion.mpr ⟨w,mem_iInter.mpr fun a => le_refl (F (fun i => (a i).val) w)⟩
  obtain ⟨ε,hε,p⟩ := lebesgue_number_lemma_of_metric isCompact_univ o c
  obtain ⟨R,hR⟩ := exists_nat_gt (max (5:ℝ) (5 / ε))
  have h₅ := (le_max_left _ _).trans_lt hR
  have hr : 0 < (R : ℝ) := by linarith
  have h : 5 / (R : ℝ) < ε := by
    rw [div_lt_iff₀ hr,mul_comm]
    exact (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)
  refine ⟨R,by exact_mod_cast h₅.le,?_⟩
  intro w a ha
  obtain ⟨t,ht⟩ := p w (mem_univ _)
  refine ⟨F a t,?_⟩
  intro w' hw'
  have e : w' ∈ Metric.ball w ε :=
    Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun i => (hw' i).trans_lt h)
  exact mem_iInter.mp (ht e) (fun i => ⟨a i,ha i⟩)

def amount (R n : ℕ) : I :=
  if h : 0 < R then ⟨(min n R : ℕ) / (R : ℝ),by
    have e : (0:ℝ) < R := by positivity
    exact ⟨by positivity,(div_le_one e).mpr (by exact_mod_cast min_le_right n R)⟩⟩
  else 0

theorem amount_one (hr : 0 < r) : amount r r = 1 := by
  apply Subtype.ext
  simp [amount,hr,div_self (show (r:ℝ) ≠ 0 by positivity)]

theorem amount_zero (r : ℕ) : amount r 0 = 0 := by
  unfold amount; split
  · apply Subtype.ext; simp
  rfl

theorem amount_dist {i j : ℕ} (hr : 0 < r) (hi : i ≤ j+5) (hj : j ≤ i+5) :
    dist (amount r i) (amount r j) ≤ 5 / (r : ℝ) := by
  have h₁ : (min i r : ℕ) ≤ min j r + 5 := by omega
  have h₂ : (min j r : ℕ) ≤ min i r + 5 := by omega
  have a : ((min i r : ℕ) : ℝ) ≤ ((min j r : ℕ) : ℝ) + 5 := by exact_mod_cast h₁
  have b : ((min j r : ℕ) : ℝ) ≤ ((min i r : ℕ) : ℝ) + 5 := by exact_mod_cast h₂
  rw [Subtype.dist_eq,Real.dist_eq]
  simp only [amount,dif_pos hr,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (by positivity)

end
end Circuit
end OrientedLatticeShift
