import OrientedShift.Panel

/-! Six distinguished points in score space. On a side of the hexagon a
single strict separation of the indices holds along the whole segment. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg


open Set

variable {d : ℕ} (D : Dial d)

theorem gap_exists : ∃ r : ℝ, 0 < r ∧ ∀ t a b, (D.count t a : ℝ) - D.count t b < r := by
  let f (i : Fin D.M × Fin 3 × Fin 3) :=
    (D.count i.1.val i.2.1 : ℝ) - D.count i.1.val i.2.2
  obtain ⟨u,h⟩ := (finite_range f).bddAbove
  refine ⟨max u 0 + 1,by linarith [le_max_right u (0:ℝ)],?_⟩
  intro t a b
  have e (k) : D.count (residue D.M t) k = D.count t k := by
    have p : Function.Periodic (fun n => D.count n k) (D.M : ℤ) :=
      fun s => D.count_per s k
    have q := p.int_mul (t/D.M) (t % D.M)
    rw [Int.cast_id,mul_comm (t / D.M),Int.emod_add_mul_ediv] at q
    rw [residue_val D.pos]
    exact q.symm
  have r : (D.count (residue D.M t) a : ℝ) - D.count (residue D.M t) b ≤ u :=
    h ⟨(⟨_,residue_lt D.pos t⟩,a,b),rfl⟩
  rw [e,e] at r
  linarith [le_max_left u (0:ℝ)]

def gap := D.gap_exists.choose

theorem large (t : ℤ) (a b : Fin 3) : (D.count t a : ℝ) - D.count t b < D.gap :=
  D.gap_exists.choose_spec.2 t a b

def corner (i j : Fin 3) : Scores :=
  fun a => if a = i then -D.gap else if a = j then D.gap else 0

def Split (S : Set (Fin 3)) (z : Scores) :=
  ∀ t a b, a ∈ S → b ∉ S → D.score t z a < D.score t z b

theorem divide_left (i j : Fin 3) : D.Split {i} (D.corner i j) := by
  rintro t a b ha hb
  have n : 0 < D.gap := D.gap_exists.choose_spec.1
  rw [mem_singleton_iff] at ha
  subst a
  change b ≠ i at hb
  rw [score,score,corner,corner,if_pos rfl,if_neg hb]
  split <;> linarith [D.large t b i]

theorem divide_right {i j : Fin 3} (h : i ≠ j) : D.Split {j}ᶜ (D.corner i j) := by
  intro t a b ha hb
  have n : 0 < D.gap := D.gap_exists.choose_spec.1
  have e : b = j := by simpa using hb
  subst b
  change a ≠ j at ha
  rw [score,score,corner,corner,if_neg h.symm,if_pos rfl,if_neg ha]
  split <;> linarith [D.large t j a]

variable {D} {S : Set (Fin 3)} {y z : Scores} {t : ℤ} {i j : Fin 3}

theorem Split.lower (h : D.Split S z) (e : Low (D.score t z) i) (p : j ∈ S) : i ∈ S := by
  by_contra hn
  exact (not_lt_of_ge (e j)) (h t j i p hn)

theorem Split.upper (h : D.Split S z) (e : High (D.score t z) i) (p : j ∉ S) : i ∉ S :=
  fun hi => (not_lt_of_ge (e j)) (h t i j hi p)

theorem Split.segment (h : D.Split S y) (k : D.Split S z) (s : I) :
    D.Split S (Path.segment y z s) := by
  by_cases q : s = 0
  · rw [q,Path.source]; exact h
  intro t a b p r
  have u := mul_le_mul_of_nonneg_left (h t a b p r).le (sub_nonneg.mpr s.property.2)
  have v := mul_lt_mul_of_pos_left (k t a b p r) (show 0 < s.val from
    lt_of_le_of_ne s.property.1 (fun e => q (Subtype.ext e.symm)))
  simp only [score,Path.segment_apply,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] at u v ⊢
  linarith

end Dial

end
end Circuit
end OrientedLatticeShift
