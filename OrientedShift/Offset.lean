import OrientedShift.Dial
import Mathlib.Tactic.FinCases

/-! Periodic perturbations of the three scores. At a wrap the third
coordinate falls relative to the other two. The sum of the first two
integer coordinates recovers every physical residue by reduction. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg


open Finset

variable {d : ℕ} (D : Dial d) (i : Fin d) (t : ℤ)

def stair (n : ℕ) (a : Fin 3) : ℤ :=
  if a = 0 then ((n+1)/2 : ℕ) else if a = 1 then (n/2 : ℕ) else 0

theorem stair_sum (n : ℕ) : stair n 0 + stair n 1 = n := by
  simp [stair]
  omega

theorem stair_step {k : ℕ} (h : 0 < k) (n : ℕ) :
    ∃ l : ℤ, 0 < l ∧ ∃ c : ℤ, ∀ a, stair (roll k n) a =
      stair n a + (if a = letter k n then l else 0) - c := by
  by_cases e : n = 2*k
  · refine ⟨k,by omega,k,?_⟩
    intro a
    fin_cases a <;> simp [e,stair,roll,letter]
    omega
  refine ⟨1,by decide,0,?_⟩
  intro a
  fin_cases a <;> simp [stair,roll,letter,e] <;> split_ifs <;> omega

def count (a : Fin 3) := ∑ i, D.w i * stair (D.read i t) a

theorem count_per (a : Fin 3) : D.count (t+D.M) a = D.count t a := by
  simp only [count,read_per]

theorem count_zero : D.count t 2 = 0 := by simp [count,stair]

theorem code : D.count t 0 + D.count t 1 ≡ t [ZMOD (D.len i : ℤ)] := by
  unfold count
  rw [← sum_add_distrib]
  simp only [← mul_add,stair_sum]
  rw [← sum_erase_add _ _ (mem_univ i)]
  have r : (∑ j ∈ univ.erase i, D.w j * (D.read j t : ℤ)) ≡ 0 [ZMOD (D.len i : ℤ)] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply dvd_sum
    intro j hj
    have e := (mem_erase.mp hj).1.symm
    apply dvd_mul_of_dvd_left
    apply Int.modEq_zero_iff_dvd.mp
    simpa [basis,e] using D.axis j i
  simpa [basis] using r.add ((D.axis i i).mul (D.mod_read i t))

theorem count_inj {u v : ℤ} (h : D.count u = D.count v) : D.read i u = D.read i v := by
  have e := D.code i u
  rw [h] at e
  exact D.read_eq i (e.symm.trans (D.code i v))

theorem count_step : ∃ l : ℤ, 0 < l ∧ ∃ c : ℤ, ∀ a,
    D.count (t+D.w i) a = D.count t a + (if a = D.label i t then l else 0) - c := by
  obtain ⟨l,p,c,e⟩ := stair_step (D.big i) (D.read i t)
  refine ⟨D.w i * l,mul_pos (D.weight i) p,D.w i * c,?_⟩
  intro a
  unfold count
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => D.w j * stair (D.read j t) a)
    (mem_univ i)]
  have s : ∑ j ∈ univ.erase i, D.w j * stair (D.read j (t+D.w i)) a =
      ∑ j ∈ univ.erase i, D.w j * stair (D.read j t) a :=
    sum_congr rfl (fun j h => by rw [read_fixed _ j t (mem_erase.mp h).1])
  rw [s,read_next,e,mul_sub,mul_add,mul_ite,mul_zero]
  unfold label
  abel

def score (z : Fin 3 → ℝ) (a : Fin 3) : ℝ := z a - D.count t a

theorem slope (z : Fin 3 → ℝ) : ∃ l : ℝ, 0 < l ∧ ∃ c : ℝ, ∀ a,
    D.score (t+D.w i) z a = D.score t z a - (if a = D.label i t then l else 0) + c := by
  obtain ⟨l,p,c,e⟩ := D.count_step i t
  refine ⟨l,by exact_mod_cast p,c,?_⟩
  intro a
  rw [score,score,e,Int.cast_sub,Int.cast_add,Int.cast_ite,Int.cast_zero]
  abel

end Dial

end
end Circuit
end OrientedLatticeShift
