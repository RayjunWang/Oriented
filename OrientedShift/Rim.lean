import OrientedShift.Corners

/-! The six sides of the filling are the canonical edges up to homotopy.
Each side stays below a common palette obtained by separating the indices. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg


open Set Room

theorem flat_triangle (x y z : Scores) :
    seg (Path.segment x y) * seg (Path.segment y z) = seg (Path.segment x z) := by
  rw [← seg_trans]
  let p := (Path.segment x y).trans (Path.segment y z)
  let q := Path.segment x z
  let H := ContinuousMap.Homotopy.affine p.toContinuousMap q.toContinuousMap
  apply across H.toContinuousMap p q (fun t => H.apply_zero t) (fun t => H.apply_one t)
  · intro t
    change Path.segment (p 0) (q 0) t = x
    simp
  intro t
  change Path.segment (p 1) (q 1) t = z
  simp

namespace Panel

variable {d : ℕ} (P : Panel) (D : Dial d) {i j k l : Fin 3} {S : Set (Fin 3)}

theorem top_corner (h : i ≠ j) : P.disk D (D.corner i j) = D.vertex (P.word i j) := by
  have p := D.divide_left i j
  have q := D.divide_right h
  have e (t) (a) (ha : a ∈ (P.disk D (D.corner i j)).opts t) : a = P.word i j (pos9 t) := by
    obtain ⟨b,rfl,hb⟩ := ha
    unfold word
    congr 1
    split_ifs at hb ⊢
    · exact p.lower hb (mem_singleton i)
    have u : b ∉ ({j}ᶜ : Set (Fin 3)) :=
      q.upper hb (show j ∉ ({j}ᶜ : Set (Fin 3)) by simp)
    simpa using u
  apply Room.ext
  intro t
  rw [D.on_word (P.valid h)]
  apply Subset.antisymm (fun a ha => e t a ha)
  apply singleton_subset_iff.mpr
  let A := P.disk D (D.corner i j)
  rw [← e t _ (A.allowed t)]
  exact A.allowed t

def slice (P : Panel) (S : Set (Fin 3)) : Slots :=
  fun r => {b | ∃ a, b = P.f r a ∧ (a ∈ S ↔ r = P.cut)}

theorem clear_slice (S : Set (Fin 3)) : Clear (P.slice S) := by
  rintro r _ _ ⟨a,rfl,e⟩ ⟨b,rfl,f⟩
  apply P.ok
  by_cases h : r = P.cut
  · subst r
    right
    rintro rfl
    exact P.next (f.mp (e.mpr rfl))
  exact Or.inl h

theorem side {y z : Scores} (p : D.Split S y) (q : D.Split S z)
    (u : i ∈ S) (v : j ∉ S) :
    push (P.disk D) (seg (Path.segment y z)) = jump (P.disk D y) (P.disk D z) := by
  have r (k) : ((P.slice S) k).Nonempty := by
    by_cases e : k = P.cut
    · exact ⟨_,i,rfl,iff_of_true u e⟩
    exact ⟨_,j,rfl,iff_of_false v e⟩
  let U := D.envelope _ (P.clear_slice S) r
  rw [← seg_map]
  apply Room.as_path (u := U)
  intro s t b hb
  obtain ⟨a,rfl,ha⟩ := hb
  refine ⟨a,rfl,?_⟩
  have f := p.segment q s
  split_ifs at ha with h
  · exact iff_of_true (f.lower ha u) h
  exact iff_of_false (f.upper ha v) h

def arm (i j : Fin 3) := push (P.disk D) (seg (Path.segment 0 (D.corner i j)))

theorem arm_dst (h : i ≠ j) : (P.arm D i j).dst = D.vertex (P.word i j) := P.top_corner D h

theorem swing (h : i ≠ j) (g : k ≠ l) (r : i = k ∨ j = l) :
    P.arm D i j * D.edge (P.word i j) (P.word k l) = P.arm D k l := by
  have e : push (P.disk D) (seg (Path.segment (D.corner i j) (D.corner k l))) =
      jump (P.disk D (D.corner i j)) (P.disk D (D.corner k l)) := by
    rcases r with rfl|rfl
    · exact P.side D (D.divide_left _ _) (D.divide_left _ _) (mem_singleton _) h.symm
    exact P.side D (D.divide_right h) (D.divide_right g)
      (show i ∈ ({j}ᶜ : Set (Fin 3)) from h) (show j ∉ ({j}ᶜ : Set (Fin 3)) by simp)
  rw [P.top_corner D h,P.top_corner D g] at e
  rw [arm,arm,edge,← e,← push_mul _ (by rfl),flat_triangle]

end Panel
end Dial

end
end Circuit
end OrientedLatticeShift
