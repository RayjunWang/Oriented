import OrientedShift.Phases

set_option autoImplicit false
open Set Filter OrientedLatticeShift.Grid
open scoped Topology

namespace OrientedLatticeShift
namespace Phases
noncomputable section
variable {d : ℕ} {S : System d}


theorem hit_near {x : FreePart d} {n : ℕ} {g : Lattice d} :
    (∃ m, Hit S x n g m) ↔ translate g x ∈ near (4 * rad n) (S.M n) := by
  rw [near_iff]
  constructor
  · rintro ⟨m,h,h'⟩
    exact ⟨m-g,by rw [δ_sub,δ_comm]; exact h,by rw [tr_add,sub_add_cancel]; exact h'⟩
  · rintro ⟨v,h,h'⟩
    rw [tr_add] at h'
    refine ⟨v+g,?_,h'⟩
    rw [δ_comm,← δ_sub,add_sub_cancel_right]
    exact h

theorem reset_local (S : System d) (n : ℕ) {f : FreePart d → Lattice d → ℚ}
    (hf : ∀ g, IsLocallyConstant fun y => f y g) (g : Lattice d) :
    IsLocallyConstant fun y => reset S y n (f y) g := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ef := (IsLocallyConstant.iff_eventually_eq _).mp (hf g) x
  by_cases h : ∃ m, Hit S x n g m
  · obtain ⟨m,hm⟩ := h
    have e : ∀ᶠ y in 𝓝 x, translate m y ∈ S.M n :=
      ((S.clop n).2.preimage (tr_cont m)).mem_nhds hm.2
    filter_upwards [ef,(IsLocallyConstant.iff_eventually_eq _).mp (hf m) x,e] with y eg em ey
    rw [reset_hit (show Hit S y n g m from ⟨hm.1,ey⟩),reset_hit hm]
    simp only [trim,plateau,index,eg,em]
  · have e : ∀ᶠ y in 𝓝 x, translate g y ∉ near (4 * rad n) (S.M n) :=
      ((clopen_near (S.clop n) _).1.isOpen_compl.preimage (tr_cont g)).mem_nhds
        (mt hit_near.mpr h)
    filter_upwards [ef,e] with y eg ey
    rw [reset_miss (mt hit_near.mp ey),reset_miss h]
    exact eg

theorem descend_local (S : System d) (n : ℕ) {f : FreePart d → Lattice d → ℚ}
    (hf : ∀ g, IsLocallyConstant fun y => f y g) (g : Lattice d) :
    IsLocallyConstant fun y => descend S y n (f y) g := by
  induction n generalizing f with
  | zero => exact hf g
  | succ n ih => exact ih (f := fun y => reset S y n (f y)) (reset_local S _ hf)

theorem approx_local (S : System d) (N : ℕ) : IsLocallyConstant (approx S N) := by
  have e := descend_local S N (f := fun _ _ => 0) (fun _ => (IsLocallyConstant.iff_eventually_eq _).mpr (fun _ => Eventually.of_forall fun _ => rfl)) 0
  rw [IsLocallyConstant.iff_eventually_eq] at e ⊢
  intro x
  filter_upwards [e x] with y hy
  simp only [approx,tint,chart,hy]

open Classical in
def color (S : System d) (x : FreePart d) : Fin 5 :=
  if h : Good S x then (stable h).choose else 0

theorem color_spec {x : FreePart d} (hx : Good S x) :
    ∃ b : ℕ, ∀ N, b ≤ N → approx S N x = color S x := by
  rw [color,dif_pos hx]
  exact (stable hx).choose_spec

theorem color_arc {x : FreePart d} (hx : Good S x) (i : Fin d) :
    P5 (color S x) (color S (translate (basis i) x)) := by
  obtain ⟨n,m,hm,h⟩ := good_marker hx
  obtain ⟨b,hb⟩ := color_spec hx
  obtain ⟨a,ha⟩ := color_spec (good_shift (basis i) hx)
  let N := n + b + a + 1
  have hn : n < N := by unfold N; omega
  have ht := agree (δ_basis i) hm h hn hn
  rw [← hb N (by unfold N; omega),← ha N (by unfold N; omega),← ht]
  exact tint_arc (descend_slow S x (zero_slow N)) i

local instance : MeasurableSpace (FreePart d) := borel _
local instance : MeasurableSpace (Fin 5) := borel _
local instance : BorelSpace (FreePart d) := ⟨rfl⟩

theorem good_meas (S : System d) : MeasurableSet {x | Good S x} := by
  simp only [Good, ofPred_exists, ofPred_forall]
  apply MeasurableSet.iUnion
  intro t
  apply MeasurableSet.iInter
  intro b
  apply MeasurableSet.iUnion
  intro n
  by_cases h : b ≤ n
  · simp only [h,true_and]
    exact ((clopen_near (S.clop n) _).2.preimage (tr_cont t)).measurableSet
  · simp [h]

theorem color_iff (S : System d) (x : FreePart d) (a : Fin 5) :
    color S x = a ↔ (Good S x ∧ ∃ b : ℕ, ∀ N, b ≤ N → approx S N x = a) ∨
      (¬ Good S x ∧ 0 = a) := by
  by_cases h : Good S x
  · simp only [h,not_true_eq_false, false_and,or_false,true_and]
    obtain ⟨b,hb⟩ := color_spec h
    constructor
    · exact fun e => ⟨b,fun N hN => (hb N hN).trans e⟩
    · rintro ⟨c,hc⟩
      exact (hb (max b c) (le_max_left _ _)).symm.trans (hc (max b c) (le_max_right _ _))
  · simp [color,h]

theorem color_meas (S : System d) :
    @Measurable _ _ (borel _) (borel _) (color S) := by
  apply measurable_to_countable'
  intro a
  change MeasurableSet {x | color S x = a}
  simp only [color_iff S _ a,ofPred_or,ofPred_and,ofPred_exists,ofPred_forall]
  apply MeasurableSet.union
  · apply (good_meas S).inter
    apply MeasurableSet.iUnion
    intro b
    apply MeasurableSet.iInter
    intro n
    exact MeasurableSet.iInter fun _ => ((approx_local S n).isClopen_fiber a).2.measurableSet
  · apply (good_meas S).compl.inter
    by_cases e : 0 = a <;> simp [e]

theorem systems (d : ℕ) :
    ∃ S : Ball d 10 → System d, ∀ x, ∃ i, Good (S i) x := by
  choose M ha hb using fun n => palette d (rad n) (rad_pos n)
  let S : Ball d 10 → System d := fun i =>
    ⟨fun n => M n i, fun n => (ha n i).1, fun n => (ha n i).2⟩
  refine ⟨S,?_⟩
  intro x
  choose i hi using fun n => hb n x
  obtain ⟨j,hj⟩ := Finite.exists_infinite_fiber i
  refine ⟨j,0,?_⟩
  intro b
  obtain ⟨n,he,hn⟩ := (Set.infinite_coe_iff.mp hj).exists_gt b
  change i n = j at he
  rw [tr_zero]
  exact ⟨n,hn.le,he ▸ hi n⟩

/-- Glue the pieces by giving the first applicable system priority on
the whole orbit. Only finitely many systems are needed. -/
theorem glue {I : Type} (F : I → System d) (s : Finset I) :
    ∃ c : FreePart d → Fin 5, Measurable c ∧
      ∀ x, (∃ i ∈ s, Good (F i) x) → ∀ j : Fin d, P5 (c x) (c (translate (basis j) x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,measurable_const,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨fun x => if Good (F i) x then color (F i) x else c x,
      Measurable.ite (good_meas (F i)) (color_meas _) hc,?_⟩
    intro x hx j
    by_cases hi : Good (F i) x
    · simp only [if_pos hi,if_pos (good_shift (basis j) hi)]
      exact color_arc hi j
    · have hno : ¬Good (F i) (translate (basis j) x) := by
        intro he
        have hh := good_shift (-(basis j)) he
        rw [tr_add,neg_add_cancel,tr_zero] at hh
        exact hi hh
      simp only [if_neg hi,if_neg hno]
      apply h
      obtain ⟨a,ha,hg⟩ := hx
      rcases Finset.mem_insert.mp ha with rfl|he
      · exact (hi hg).elim
      · exact ⟨a,he,hg⟩

theorem all_dimensions (d : ℕ) : BorelTo d P5 := by
  classical
  obtain ⟨F,hF⟩ := systems d
  let _ := Fintype.ofFinite (Ball d 10)
  obtain ⟨c,hc,h⟩ := glue F Finset.univ
  refine ⟨c,hc,?_⟩
  rintro x _ ⟨i,rfl⟩
  obtain ⟨a,ha⟩ := hF x
  exact h x ⟨a, Finset.mem_univ a,ha⟩ i

end
end Phases

theorem borel_upper (d : ℕ) (_hd : 1 < d) : BorelTo d P5 :=
  Phases.all_dimensions d

end OrientedLatticeShift
