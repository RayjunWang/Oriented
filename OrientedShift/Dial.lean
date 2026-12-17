import OrientedShift.Scale
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq

/-! Independent odd periods for the physical directions and a nine-cycle
for the word. A single phase parameter records all of them. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
open Leg


open Grid

def oddLen (k : ℕ) := 2*k+1

structure Dial (d : ℕ) where
  M : ℕ
  pos : 0 < M
  nine : 9 ∣ M
  K : Fin d → ℕ
  big : ∀ i, 0 < K i
  divides : ∀ i, oddLen (K i) ∣ M
  χ : Lattice d →+ ℤ
  weight : ∀ i, 0 < χ (basis i)
  layer : ∀ i, χ (basis i) ≡ -1 [ZMOD 9]
  axis : ∀ i j, χ (basis i) ≡ basis i j [ZMOD (oddLen (K j) : ℤ)]

namespace Dial

variable {d : ℕ}

def stage : ℕ → ℕ
  | 0 => 4
  | n+1 => stage n * oddLen (stage n)

theorem stage_pos (n : ℕ) : 0 < stage n := by
  induction n with
  | zero => decide
  | succ n ih => rw [stage]; exact Nat.mul_pos ih (Nat.succ_pos _)

theorem factor {m n : ℕ} (h : m < n) : oddLen (stage m) ∣ stage n := by
  induction n, h using Nat.le_induction with
  | base => rw [stage]; exact dvd_mul_left _ _
  | succ n _ ih => rw [stage]; exact dvd_mul_of_dvd_left ih _

theorem separate {m n : ℕ} (h : m < n) :
    Nat.Coprime (oddLen (stage m)) (oddLen (stage n)) := by
  apply Nat.Coprime.coprime_dvd_left (factor h)
  rw [show oddLen (stage n) = 1+2*stage n by unfold oddLen; omega,
    Nat.coprime_add_mul_right_right]
  simp

def linear (a : Fin d → ℕ) : Lattice d →+ ℤ where
  toFun v := ∑ i, (a i : ℤ) * v i
  map_zero' := by simp
  map_add' v w := by simp [mul_add,Finset.sum_add_distrib]

theorem linear_basis (a : Fin d → ℕ) (i : Fin d) : linear a (basis i) = a i := by
  simp [linear,basis]

theorem exists_dial (d : ℕ) : Nonempty (Dial d) := by
  let s (i : Fin (d+1)) := oddLen (stage i.val)
  have ps (i) : 0 < s i := Nat.succ_pos _
  have pc : (↑(Finset.univ : Finset (Fin (d+1))) : Set _).Pairwise
      (Function.onFun Nat.Coprime s) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with p|p
    · exact separate p
    exact (separate p).symm
  let r (i : Fin d) (j : Fin (d+1)) := if j = 0 then 8 else if j = i.succ then 1 else 0
  let a (i : Fin d) :=
    Nat.chineseRemainderOfFinset (r i) s Finset.univ (fun j _ => (ps j).ne') pc
  have e (i : Fin d) : (a i).val ≡ 8 [MOD 9] := (a i).property 0 (Finset.mem_univ _)
  have f (i j : Fin d) : (a i).val ≡ (if j = i then 1 else 0) [MOD s j.succ] := by
    simpa [r] using (a i).property j.succ (Finset.mem_univ _)
  have dvd (i) : s i ∣ ∏ j, s j := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  refine ⟨∏ j, s j,Finset.prod_pos (fun j _ => ps j),dvd 0,
    fun i => stage i.succ.val,fun _ => stage_pos _,fun i => dvd i.succ,
    linear (fun i => (a i).val),?_,?_,?_⟩
  · intro i
    rw [linear_basis]
    have z := e i
    change (a i).val % 9 = 8 % 9 at z
    omega
  · intro i
    rw [linear_basis]
    exact (Int.natCast_modEq_iff.mpr (e i)).trans (by decide)
  intro i j
  rw [linear_basis,basis]
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using Int.natCast_modEq_iff.mpr (f i j)

variable (D : Dial d) (i : Fin d) (t : ℤ)

abbrev w := D.χ (basis i)
abbrev len := oddLen (D.K i)

theorem len_pos : 0 < D.len i := Nat.succ_pos _
def read := residue (D.len i) t

theorem read_bound : D.read i t ≤ 2 * D.K i :=
  Nat.le_of_lt_succ (residue_lt (D.len_pos i) t)

theorem mod_read : (D.read i t : ℤ) ≡ t [ZMOD (D.len i : ℤ)] := by
  rw [read,residue_val (D.len_pos i)]
  exact Int.mod_modEq _ _

theorem read_eq {u v : ℤ} (e : u ≡ v [ZMOD (D.len i : ℤ)]) : D.read i u = D.read i v :=
  congrArg Int.toNat e

theorem read_per : D.read i (t+D.M) = D.read i t := by
  apply D.read_eq
  have h : (D.len i : ℤ) ∣ (D.M : ℤ) := by exact_mod_cast D.divides i
  simpa only [add_zero] using (Int.ModEq.refl t).add (Int.modEq_zero_iff_dvd.mpr h)

theorem read_fixed {j : Fin d} (h : i ≠ j) : D.read i (t + D.w j) = D.read i t := by
  apply D.read_eq
  simpa [basis,h] using (Int.ModEq.refl t).add (D.axis j i)

def roll (k n : ℕ) : ℕ := if n = 2*k then 0 else n+1

theorem read_next : D.read i (t + D.w i) = roll (D.K i) (D.read i t) := by
  have e : (D.read i (t+D.w i) : ℤ) ≡ (D.read i t : ℤ) + 1 [ZMOD (D.len i : ℤ)] := by
    have c := (D.mod_read i (t + D.w i)).trans ((D.mod_read i t).symm.add (D.axis i i))
    simpa [basis] using c
  rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,Int.natCast_modEq_iff] at e
  change D.read i (t+D.w i) % D.len i = (D.read i t + 1) % D.len i at e
  rw [Nat.mod_eq_of_lt (show D.read i (t+D.w i) < D.len i from
    Nat.lt_succ_of_le (D.read_bound i _))] at e
  rw [e,roll]
  split
  · rename_i h
    rw [h]; exact Nat.mod_self _
  · exact Nat.mod_eq_of_lt (by unfold len oddLen; have := D.read_bound i t; omega)

def letter (k n : ℕ) : Fin 3 :=
  if n = 2*k then 2 else if n % 2 = 0 then 0 else 1

theorem different {k n : ℕ} (h : 0 < k) :
    letter k n ≠ letter k (roll k n) := by
  unfold roll letter
  split_ifs <;> omega

def label := letter (D.K i) (D.read i t)

theorem change : D.label i t ≠ D.label i (t+D.w i) := by
  unfold label
  rw [read_next]
  exact different (D.big i)

end Dial

end
end Circuit
end OrientedLatticeShift
