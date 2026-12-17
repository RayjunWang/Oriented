import OrientedShift.Grid
import Definitions.Def_OrientedLatticeShift

set_option autoImplicit false
open Set TopologicalSpace

namespace OrientedLatticeShift
namespace Grid

variable {d : ℕ}

@[simp] theorem tr_zero (x : FreePart d) : translate 0 x = x := by
  apply Subtype.ext
  funext t
  simp [translate, shift]

theorem tr_add (g h : Lattice d) (x : FreePart d) :
    translate g (translate h x) = translate (g + h) x := by
  apply Subtype.ext
  funext t
  simp [translate, shift, add_assoc]

theorem tr_inj (x : FreePart d) : Function.Injective (fun g => translate g x) := by
  intro g h e
  have he : translate (g - h) x = x := by
    rw [show g - h = -h + g by abel, ← tr_add,show translate g x = translate h x from e,
      tr_add, neg_add_cancel,tr_zero]
  exact sub_eq_zero.mp (x.property _ (congrArg Subtype.val he))

theorem tr_cont (g : Lattice d) : Continuous (@translate d g) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun h => (continuous_apply (h + g)).comp continuous_subtype_val


/-- Separation is measured along each orbit. -/
def Apart (r : ℕ) (A : Set (FreePart d)) : Prop :=
  ∀ x ∈ A, ∀ g : Lattice d, δ g 0 ≤ r → translate g x ∈ A → g = 0

theorem apart_pair {A : Set (FreePart d)} {r : ℕ} (ha : Apart r A) {x : FreePart d}
    {g h : Lattice d} (hg : translate g x ∈ A) (hh : translate h x ∈ A)
    (hne : δ g h ≤ r) : g = h := by
  apply sub_eq_zero.mp
  exact ha _ hh (g - h) (by rw [δ_sub]; exact hne)
    (by rw [tr_add,sub_add_cancel]; exact hg)

theorem apart_neighborhood (x : FreePart d) (r : ℕ) :
    ∃ A : Set (FreePart d), IsClopen A ∧ x ∈ A ∧ Apart r A := by
  have spot (g : Ball d r) : ∃ j, g.val ≠ 0 → x.val j ≠ x.val (j + g.val) := by
    by_cases he : g.val = 0
    · exact ⟨0,fun h => (h he).elim⟩
    by_contra! h
    exact he (x.property g.val (funext fun j => (h j).2.symm))
  choose j hj using spot
  let A (g : Lattice d) : Set (FreePart d) := {y | y.val g = x.val g}
  have ha (g : Lattice d) : IsClopen (A g) :=
    (isClopen_discrete {x.val g}).preimage
       (show Continuous (fun y : FreePart d => y.val g) from
         (continuous_apply g).comp continuous_subtype_val)
  refine ⟨⋂ g : Ball d r, A (j g) ∩ A (j g + g.val),
    isClopen_iInter_of_finite fun g => (ha _).inter (ha _),
    mem_iInter.mpr (fun _ => ⟨rfl,rfl⟩),?_⟩
  intro y hy g hg hit
  by_contra ne
  let v : Ball d r := ⟨g,hg⟩
  have hy₁ : y.val (j v + g) = x.val (j v + g) := (mem_iInter.mp hy v).2
  have hy₂ : y.val (j v + g) = x.val (j v) := (mem_iInter.mp hit v).1
  exact hj v ne (hy₂.symm.trans hy₁)

theorem apart_cover (d r : ℕ) :
    ∃ U : ℕ → Set (FreePart d), (∀ n, IsClopen (U n) ∧ Apart r (U n)) ∧
      ∀ x, ∃ n, x ∈ U n := by
  classical
  choose A ho hi ha using fun x : FreePart d => apart_neighborhood x r
  have cover : (univ : Set (FreePart d)) ⊆ ⋃ x, A x :=
    fun x _ => mem_iUnion.mpr ⟨x,hi x⟩
  obtain ⟨s,hs,hc⟩ := isLindelof_univ.elim_countable_subcover A (fun x => (ho x).2) cover
  rcases s.eq_empty_or_nonempty with h | h
  · subst s
    refine ⟨fun _ => ∅, fun _ => ⟨isClopen_empty,fun _ h => h.elim⟩,?_⟩
    intro x
    simpa using hc (mem_univ x)
  obtain ⟨e,he⟩ := Set.Countable.exists_surjective h hs
  refine ⟨fun n => A (e n),fun n => ⟨ho _, ha _⟩,?_⟩
  intro x
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hc (mem_univ x))
  obtain ⟨hy,hxy⟩ := mem_iUnion.mp hy
  obtain ⟨n,hn⟩ := he ⟨y,hy⟩
  exact ⟨n, by change x ∈ A (e n); rw [hn]; exact hxy⟩

def near (r : ℕ) (A : Set (FreePart d)) : Set (FreePart d) :=
  ⋃ g : Ball d r, translate g.val ⁻¹' A

theorem near_iff {r : ℕ} {A : Set (FreePart d)} {x : FreePart d} :
    x ∈ near r A ↔ ∃ g : Lattice d, δ g 0 ≤ r ∧ translate g x ∈ A := by
  simp [near, Ball]

theorem clopen_near {A : Set (FreePart d)} (ha : IsClopen A) (r : ℕ) :
    IsClopen (near r A) :=
  isClopen_iUnion_of_finite fun _ => ha.preimage (tr_cont _)

def greedy (r : ℕ) (U : ℕ → Set (FreePart d)) : ℕ → Set (FreePart d)
  | 0 => ∅
  | n + 1 => greedy r U n ∪ (U n \ near r (greedy r U n))

theorem greedy_mono (r : ℕ) (U : ℕ → Set (FreePart d)) : Monotone (greedy r U) :=
  monotone_nat_of_le_succ fun n => by rw [greedy]; exact subset_union_left

theorem greedy_ok (r : ℕ) {U : ℕ → Set (FreePart d)}
    (hs : ∀ n, IsClopen (U n) ∧ Apart r (U n)) (n : ℕ) :
    IsClopen (greedy r U n) ∧ Apart r (greedy r U n) := by
  induction n with
  | zero => exact ⟨isClopen_empty,fun _ h => h.elim⟩
  | succ n ih =>
    rw [greedy]
    refine ⟨ih.1.union ((hs n).1.diff (clopen_near ih.1 _)),?_⟩
    intro x hx g hg hy
    rcases hx with hx|⟨hx,ex⟩ <;> rcases hy with hy|⟨hy,ey⟩
    · exact ih.2 x hx g hg hy
    · exfalso
      apply ey
      apply near_iff.mpr
      have hneg : δ (-g) 0 = δ g 0 := by simp [δ]
      exact ⟨-g,hneg ▸ hg,by rw [tr_add,neg_add_cancel,tr_zero]; exact hx⟩
    · exact (ex (near_iff.mpr ⟨g,hg,hy⟩)).elim
    · exact (hs n).2 _ hx _ hg hy

/-- A clopen maximal separated set, constructed by countably many greedy rounds.
Its complement is open because every omitted point has a nonzero witness. -/
theorem net (d r : ℕ) : ∃ A : Set (FreePart d), IsClopen A ∧ Apart r A ∧
    ∀ x, x ∈ near r A := by
  obtain ⟨U,hs,hc⟩ := apart_cover d r
  let A := ⋃ n, greedy r U n
  have ho : IsOpen A := isOpen_iUnion fun n => (greedy_ok r hs n).1.2
  have ha : Apart r A := by
    intro x hx g hg hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hy
    exact (greedy_ok r hs (max n m)).2 _ (greedy_mono r U (le_max_left _ _) hn)
      _ hg (greedy_mono r U (le_max_right _ _) hm)
  have cover (x) : x ∈ near r A := by
    obtain ⟨n,hn⟩ := hc x
    by_cases he : x ∈ near r (greedy r U n)
    · obtain ⟨g,hg,hx⟩ := near_iff.mp he
      exact near_iff.mpr ⟨g,hg,mem_iUnion.mpr ⟨n,hx⟩⟩
    · have hx : x ∈ greedy r U (n+1) := by rw [greedy]; exact Or.inr ⟨hn,he⟩
      exact near_iff.mpr ⟨0,by simp,by rw [tr_zero]; exact mem_iUnion.mpr ⟨n+1,hx⟩⟩
  refine ⟨A,⟨isOpen_compl_iff.mp ?_,ho⟩,ha,cover⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨g,hg,hx'⟩ := near_iff.mp (cover x)
  refine ⟨translate g ⁻¹' A,?_,ho.preimage (tr_cont _),hx'⟩
  intro y hy hy'
  have he := ha _ hy' g hg hy
  rw [he,tr_zero] at hx'
  exact hx hx'

/-- A bounded palette of translates of a separated set covers at a smaller
radius. Its size is independent of the scale. -/
theorem palette (d r : ℕ) (hr : 0 < r) :
    ∃ M : Ball d 10 → Set (FreePart d),
      (∀ i, IsClopen (M i) ∧ Apart (10*r) (M i)) ∧ ∀ x, ∃ i, x ∈ near r (M i) := by
  obtain ⟨A,ho,ha,hc⟩ := net d (10*r)
  let v (i : Ball d 10) : Lattice d := fun j => r * i.val j
  refine ⟨fun i => translate (v i) ⁻¹' A,fun i => ⟨ho.preimage (tr_cont _),?_⟩,?_⟩
  · intro x hx g hg hy
    apply ha _ hx _ hg
    rw [tr_add,add_comm,← tr_add]
    exact hy
  intro x
  obtain ⟨g,hg,hx⟩ := near_iff.mp (hc x)
  have hr' : (0 : ℤ) < r := by omega
  let a : Lattice d := fun j => g j / (r : ℤ)
  have small : δ a 0 ≤ 10 := by
    apply δ_le.mpr
    intro j
    have hh := δ_le.mp hg j
    rw [Pi.zero_apply] at hh ⊢
    have hlo : (-10 : ℤ) ≤ g j / r := (Int.le_ediv_iff_mul_le hr').mpr (by omega)
    have hhi : g j / (r : ℤ) < 11 := (Int.ediv_lt_iff_lt_mul hr').mpr (by omega)
    unfold a
    omega
  let i : Ball d 10 := ⟨a,small⟩
  refine ⟨i,near_iff.mpr ⟨g - v i,?_,?_⟩⟩
  · rw [δ_sub]
    apply δ_le.mpr
    intro j
    change (g j - r * (g j / (r : ℤ))).natAbs ≤ r
    rw [← Int.emod_def]
    have h1 := Int.emod_nonneg (g j) (ne_of_gt hr')
    have h2 := Int.emod_lt_of_pos (g j) hr'
    omega
  · change translate (v i) (translate (g - v i) x) ∈ A
    rw [tr_add,add_sub_cancel]
    exact hx

end Grid
end OrientedLatticeShift
