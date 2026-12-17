import OrientedShift.Routes
import Mathlib.Data.List.FinRange

/-! Parallel moves on one residue class, including the product equation
for a family of disjoint, translated cubes. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Sites
open Trace Tokens

noncomputable section

variable {N D : ℕ} {V : Type} {E : Network V}

def offset (j : Fin N) : RingSite N := j.val • (3 : RingSite N)

theorem offset_pick (j : Fin N) : offset j = pick 0 j := by
  simp only [pick,offset,nsmul_eq_mul,ZMod.val_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat,
    mul_comm _ (3 : RingSite N)]

@[simp] theorem lane_offset (j : Fin N) : lane N (offset j) = 0 := by
  rw [offset_pick,lane_pick]

theorem offset_inj : Function.Injective (offset (N := N)) := by
  intro i j e
  rw [offset_pick,offset_pick] at e
  exact pick_inj 0 e

theorem offset_far (s : RingSite N) (i j : Fin N) : ¬ Near (s+offset i) (s+offset j) := by
  intro e
  have h := lane_near e
  simp only [map_add,lane_offset,add_zero] at h
  exact near3_ne _ h

def Far (s t : RingSite N) := s ≠ t ∧ ¬Near s t

theorem far_self (s : RingSite N) {i j : Fin N} (e : i ≠ j) :
    Far (s+offset i) (s+offset j) :=
  ⟨fun h => e (offset_inj (add_left_cancel h)),offset_far s _ _⟩

theorem far_cross (s : RingSite N) {i j : Fin N} (e : i ≠ j) :
    Far (s+offset i) (s+1+offset j) := by
  rw [add_right_comm s 1]
  have l := far_self s e
  refine ⟨fun h => l.2 (.inl h),?_⟩
  rintro (h|h)
  · have q := congrArg (lane N) h
    simp only [map_add,lane_offset,add_zero,map_one,add_assoc] at q
    exact (by decide : (1 : J)+1 ≠ 0) (add_left_cancel (q.symm.trans (add_zero _).symm))
  exact l.1 (add_right_cancel h).symm

theorem Far.swap {s t : RingSite N} (h : Far s t) : Far t s :=
  ⟨h.1.symm,fun e => h.2 (near_symm e)⟩

theorem Far.comm {s t : RingSite N} (h : Far s t) (u v : List (Edge E)) :
    Commute (spell s u) (spell t v) := commute_spell h.1 (fun e => (h.2 e).elim)

abbrev Column (E : Network V) (N : ℕ) := Fin N → List (Edge E)

def part (s : RingSite N) (u : Column E N) (i : Fin N) := spell (s+offset i) (u i)

def column (s : RingSite N) (u : Column E N) := batch (part s u) (List.finRange N)

theorem column_len (s : RingSite N) (u : Column E N) (h : ∀ i, (u i).length ≤ D) :
    len (column s u) ≤ N*D := by
  simpa only [column,List.length_finRange] using batch_bound (f := part s u)
    (fun i => (len_spell _ _).trans (h i)) (List.finRange N)

theorem column_back (s : RingSite N) (u : Column E N) :
    column s (fun i => back (u i)) = (column s u)⁻¹ := by
  unfold column
  rw [← batch_inv (f := part s u) (List.nodup_finRange N)
    (fun i j he => (far_self s he).comm (u i) (u j))]
  unfold part
  simp only [spell_back]

theorem spin_column (k s : RingSite N) (u : Column E N) :
    spin k (column s u) = column (s+k) u := by
  unfold column
  rw [batch_map]
  unfold part
  simp only [spin_spell,add_right_comm s _ k]

theorem column_cube (s : RingSite N) {u v w x y z : Column E N}
    (h : ∀ i, Cube (u i) (v i) (w i) (x i) (y i) (z i)) :
    column s u * column (s+1) v * column s w * column (s+1) x *
      column s y * column (s+1) z = 1 := by
  unfold column
  have nd := List.nodup_finRange N
  have c₁ (i j : Fin N) (e : i ≠ j) : Commute (part s u i) (part (s+1) v j) :=
    (far_cross s e).comm _ _
  rw [batch_mul nd c₁,batch_mul nd,batch_mul nd,batch_mul nd,batch_mul nd]
  · apply List.prod_eq_one
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    simpa only [part,add_right_comm s 1] using (h i).place (s+offset i)
  all_goals
    intro i j he
    repeat' first
      | apply Commute.mul_left
      | exact (far_self s he).comm _ _
      | exact (far_cross s he).comm _ _
      | exact (far_self (s+1) he).comm _ _
      | exact (far_cross s he.symm).swap.comm _ _

variable [NeZero N]

theorem next_index (i : Fin N) :
    (i+1 : Fin N).val = i.val+1 ∨ ((i+1 : Fin N).val = 0 ∧ i.val+1 = N) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Fin.val_add_one]
    split
    · rename_i h; subst i; simp
    exact .inl rfl

theorem offset_next (i : Fin N) : offset (i+1) = offset i + 3 := by
  unfold offset
  rcases next_index i with e|⟨e,k⟩
  · rw [e,succ_nsmul]
  rw [e,zero_smul,← succ_nsmul,k,site_period]

theorem cycle_perm : ((List.finRange N).map fun i => i+1).Perm (List.finRange N) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange N).map
    (show Function.Injective (fun i : Fin N => i+1) from fun _ _ => add_right_cancel))
    (List.nodup_finRange N)).mpr
  intro i
  exact ⟨fun _ => List.mem_finRange i,
    fun _ => List.mem_map.mpr ⟨i-1,List.mem_finRange _,sub_add_cancel _ _⟩⟩

theorem column_cycle (s : RingSite N) (u : Column E N) :
    column (s+3) (fun i => u (i+1)) = column s u := by
  unfold column
  have h := batch_perm (f := part s u) cycle_perm
    (fun i j e => (far_self s e).comm (u i) (u j))
  rw [← h]
  unfold part
  simp only [batch,List.map_map,Function.comp_def,offset_next,← add_assoc,
    add_right_comm s 3]

omit [NeZero N] in
theorem partial_column (s : RingSite N) (u : Column E N) (l : List (Fin N))
    (x y : RingSite N → V) (vx : Valid x) (nd : l.Nodup)
    (h : ∀ i ∈ l, Walk (u i) (x (s+offset i)) (y (s+offset i)))
    (e : ∀ i ∈ l, ∀ a ∈ u i, ∀ j, Near (s+offset i) j → ¬a.has (x j)) :
    ∃ z, Legal (motion _ E) (batch (part s u) l) x z ∧
      (∀ i ∈ l, z (s+offset i) = y (s+offset i)) ∧
      (∀ t, (∀ i ∈ l, t ≠ s+offset i) → z t = x t) := by
  induction l generalizing x with
  | nil => exact ⟨x,by simp,by simp,fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    have ne (j : Fin N) (hj : j ∈ l) : s+offset j ≠ s+offset i :=
      (far_self s (show j ≠ i by rintro rfl; contradiction)).1
    obtain ⟨p,hp,pi,pj⟩ := edit_path vx (h i (by simp)) (e i (by simp))
    have h' (j : Fin N) (hj : j ∈ l) : Walk (u j) (p (s+offset j)) (y (s+offset j)) := by
      rw [pj _ (ne _ hj)]; exact h _ (List.mem_cons_of_mem _ hj)
    have e' (j : Fin N) (hj : j ∈ l) (a : Edge E) (ha : a ∈ u j)
        (t : RingSite N) (ht : Near (s+offset j) t) : ¬a.has (p t) := by
      rw [pj _ (fun l => offset_far _ j i (l ▸ ht))]
      exact e _ (List.mem_cons_of_mem _ hj) _ ha _ ht
    obtain ⟨z,hz,zi,zj⟩ := ih p (end_valid hp vx) hl h' e'
    rw [batch_cons]
    refine ⟨z,hp.mul hz,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (zj _ (fun _ h => (ne _ h).symm)).trans pi
      exact zi j hj
    intro t ht
    exact (zj _ (fun _ h => ht _ (List.mem_cons_of_mem _ h))).trans (pj _ (ht i (by simp)))

omit [NeZero N] in
theorem column_legal (s : RingSite N) (u : Column E N) (x y : RingSite N → V) (vx : Valid x)
    (h : ∀ i, Walk (u i) (x (s+offset i)) (y (s+offset i)))
    (e : ∀ i, ∀ a ∈ u i, ∀ j, Near (s+offset i) j → ¬a.has (x j))
    (f : ∀ t, (∀ i, t ≠ s+offset i) → y t = x t) :
    Legal (motion _ E) (column s u) x y := by
  obtain ⟨z,hz,zi,zj⟩ := partial_column s u (List.finRange N) x y vx
    (List.nodup_finRange _) (fun i _ => h i) (fun i _ => e i)
  have eq : z = y := by
    ext t
    by_cases k : ∃ i, t = s+offset i
    · obtain ⟨i,rfl⟩ := k; exact zi i (List.mem_finRange i)
    have o (i : Fin N) : t ≠ s+offset i := fun e => k ⟨i,e⟩
    exact (zj _ (fun i _ => o i)).trans (f _ o).symm
  subst y
  exact hz

end

end Sites
end OrientedLatticeShift
