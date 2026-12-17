import OrientedShift.Offset
import Mathlib.Data.Finset.Max

/-! Minimum and maximum choices with opposite tie-breaking orders.
A conflict can occur only along a line of ties at each endpoint. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg


open Finset

abbrev Scores := Fin 3 → ℝ

def Low (s : Scores) (a : Fin 3) : Prop := ∀ b, s a ≤ s b
def High (s : Scores) (a : Fin 3) : Prop := ∀ b, s b ≤ s a

theorem low_exists (s : Scores) :
    ∃ a, Low s a ∧ ∀ b, s a = s b → a ≤ b := by
  classical
  obtain ⟨i,_,hi⟩ := exists_min_image univ s univ_nonempty
  let S := univ.filter (fun j => s j = s i)
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨a,h,k⟩ := exists_min_image S id ne
  have e := (mem_filter.mp h).2
  exact ⟨a,fun j => e.le.trans (hi j (mem_univ j)),fun b t =>
    k b (mem_filter.mpr ⟨mem_univ _,t.symm.trans e⟩)⟩

theorem high_exists (s : Scores) :
    ∃ a, High s a ∧ ∀ b, s a = s b → b ≤ a := by
  classical
  obtain ⟨i,_,hi⟩ := exists_max_image univ s univ_nonempty
  let S := univ.filter (fun j => s j = s i)
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨a,h,k⟩ := exists_max_image S id ne
  have e := (mem_filter.mp h).2
  exact ⟨a,fun j => (hi j (mem_univ j)).trans e.ge,fun b t =>
    k b (mem_filter.mpr ⟨mem_univ _,t.symm.trans e⟩)⟩

def low (s : Scores) := (low_exists s).choose
def high (s : Scores) := (high_exists s).choose

theorem picked_low (s : Scores) : Low s (low s) := (low_exists s).choose_spec.1
theorem picked_high (s : Scores) : High s (high s) := (high_exists s).choose_spec.1

def Line (s : Scores) (j : Fin 3) : Prop := ∀ a b, a ≠ j → b ≠ j → s a = s b

def Flat (s : Scores) : Prop := ∀ a b, s a = s b

theorem third : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide

theorem meet {s : Scores} {i j : Fin 3} (a : Line s i) (b : Line s j) (e : i ≠ j) :
    Flat s := by
  obtain ⟨k,p,q⟩ := third i j
  have r (l) : s l = s k := by
    by_cases h : l = i
    · rw [h]; exact b _ _ e q
    exact a _ _ h p
  exact fun l m => (r l).trans (r m).symm

variable {d : ℕ} (D : Dial d) (i : Fin d) (t : ℤ) (z : Scores)

theorem ties {a : Fin 3} (h : Low (D.score t z) a)
    (k : High (D.score (t+D.w i) z) a) :
    a ≠ D.label i t ∧ Line (D.score t z) (D.label i t) ∧
      Line (D.score (t+D.w i) z) (D.label i t) := by
  obtain ⟨l,p,c,e⟩ := D.slope i t z
  have n : a ≠ D.label i t := by
    intro eq
    obtain ⟨b,hb,_⟩ := third (D.label i t) a
    have r := k b
    rw [e,e,if_neg hb,if_pos eq] at r
    linarith [h b]
  have even (b) (m : b ≠ D.label i t) : D.score t z b = D.score t z a := by
    have r := k b
    rw [e,e,if_neg m,if_neg n] at r
    linarith [h b]
  refine ⟨n,fun b u g f => (even _ g).trans (even _ f).symm,?_⟩
  intro b u g f
  rw [e,e,if_neg g,if_neg f,even b g,even u f]

theorem distinct :
    low (D.score t z) ≠ high (D.score (t+D.w i) z) := by
  intro e
  have h := (low_exists (D.score t z)).choose_spec
  have k := (high_exists (D.score (t+D.w i) z)).choose_spec
  change Low _ (low _) ∧ ∀ b, D.score t z (low (D.score t z)) = D.score t z b →
    low (D.score t z) ≤ b at h
  change High _ (high _) ∧ ∀ b, D.score (t+D.w i) z (high (D.score (t+D.w i) z)) =
    D.score (t+D.w i) z b → b ≤ high (D.score (t+D.w i) z) at k
  rw [← e] at k
  obtain ⟨n,r,s⟩ := D.ties i t z h.1 k.1
  obtain ⟨b,p,q⟩ := third (D.label i t) (low (D.score t z))
  exact q (le_antisymm (k.2 _ (s _ _ n p)) (h.2 _ (r _ _ n p)))

end Dial

end
end Circuit
end OrientedLatticeShift
