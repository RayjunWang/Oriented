import OrientedShift.Reading

/-! The two-step motion along each transverse generator.
One triangular relation telescopes. The other is a row of cubes. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites

noncomputable section

variable {N D : ℕ} {C V : Type} {E : Network V} {R : C → C → Prop}
  {p q r : L} {c : L → C} {i j k : Fin 3}

theorem cube_row (h : LegalColor R c) (A : Routes R E D) (p : L) (i j k : Fin 3) :
    swap (N := N) A c p i j * swap A c (p+basis j) i k *
      swap A c p j k * swap A c (p+basis k) j i *
      swap A c p k i * swap A c (p+basis i) k j = 1 := by
  unfold swap
  simp only [map_add,height_step]
  apply column_cube
  intro n
  have l (q : L) (m : Fin 3) : R (c (q+drift n)) (c (q+basis m+drift n)) := by
    rw [drift_step]; exact h _ _
  have b : Box R (c (p+drift n)) (c (p+basis i+drift n)) (c (p+basis j+drift n))
      (c (p+basis k+drift n)) (c (p+basis i+basis j+drift n))
      (c (p+basis i+basis k+drift n)) (c (p+basis j+basis k+drift n))
      (c (p+basis i+basis j+basis k+drift n)) := by
    refine ⟨l _ _,l _ _,l _ _,l _ _,?_,l _ _,?_,l _ _,?_,l _ _,?_,?_⟩
    · rw [add_right_comm p (basis i) (basis j)]; exact l _ _
    · rw [add_right_comm p (basis i) (basis k)]; exact l _ _
    · rw [add_right_comm p (basis j) (basis k)]; exact l _ _
    · rw [add_right_comm (p+basis i) (basis j) (basis k)]; exact l _ _
    rw [add_right_comm p (basis i) (basis j),add_right_comm (p+basis j) (basis i) (basis k)]
    exact l _ _
  unfold cell
  rw [add_right_comm p (basis j) (basis i),add_right_comm p (basis k) (basis j),
    add_right_comm p (basis k) (basis i),
    show p+basis j+basis k+basis i=p+basis i+basis j+basis k by abel,
    show p+basis i+basis k+basis j=p+basis i+basis j+basis k by abel]
  exact A.cube b

/-- A translate in each coordinate moves one step from the end of
each block of three to the beginning. -/
def east (A : Routes R E D) (c : L → C) (p : L) : B (RingSite N) E :=
  swap A c (p+X+Y) 2 0 * swap A c (p+X) 1 0

def north (A : Routes R E D) (c : L → C) (p : L) : B (RingSite N) E :=
  swap A c p 0 1 * swap A c (p+X+Y) 2 1

def westDown (A : Routes R E D) (c : L → C) (p : L) : B (RingSite N) E :=
  swap A c (p+X) 1 2 * swap A c p 0 2

theorem east_bound (h : LegalColor R c) (A : Routes R E D) (p : L) :
    len (east (N := N) A c p) ≤ 2*N*D := by
  unfold east
  rw [Nat.mul_assoc 2 N D,two_mul]
  exact (len_mul _ _).trans (Nat.add_le_add (swap_bound h _ _ _ _) (swap_bound h _ _ _ _))

theorem north_bound (h : LegalColor R c) (A : Routes R E D) (p : L) :
    len (north (N := N) A c p) ≤ 2*N*D := by
  unfold north
  rw [Nat.mul_assoc 2 N D,two_mul]
  exact (len_mul _ _).trans (Nat.add_le_add (swap_bound h _ _ _ _) (swap_bound h _ _ _ _))

theorem westDown_bound (h : LegalColor R c) (A : Routes R E D) (p : L) :
    len (westDown (N := N) A c p) ≤ 2*N*D := by
  unfold westDown
  rw [Nat.mul_assoc 2 N D,two_mul]
  exact (len_mul _ _).trans (Nat.add_le_add (swap_bound h _ _ _ _) (swap_bound h _ _ _ _))

theorem triangle (h : LegalColor R c) (A : Routes R E D) (p : L) :
    east (N := N) A c p * north A c (p+X) * westDown A c (p+X+Y) = 1 := by
  unfold east north westDown
  rw [add_right_comm (p+X) X Y,swap_inv h A _ 0 1,swap_inv h A _ 1 2,swap_inv h A _ 0 2]
  simp [mul_assoc]

variable [NeZero N]

theorem flat (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    east (N := N) A c p * north A c (p+X) = north A c p * east A c (p+Y) := by
  suffices e' : (east (N := N) A c p * north A c (p+X)) * westDown A c (p+X+Y) =
      (north A c p * east A c (p+Y)) * westDown A c (p+X+Y) from mul_right_cancel e'
  rw [triangle h]
  have a := cube_row (N := N) h A (p+X+Y) 2 1 0
  have eq : p+X+Y+basis 2 = p+diag := by unfold diag Z; abel
  rw [eq,swap_diag e] at a
  symm
  unfold east north westDown
  rw [add_right_comm p Y X]
  have a' := mul_eq_one_comm.mp a
  simpa only [X,Y,← mul_assoc] using a'

theorem east_legal (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    Legal (motion _ E) (east (N := N) A c p) (state A c p) (state A c (p+X)) := by
  have f := e.comp A.col
  have l := swap_legal (i := 2) (j := 0) (k := 1) h e A (p+X+Y)
    (show Z+X+Y = diag by unfold diag; abel)
  have m := swap_legal (i := 1) (j := 0) (k := 2) h e A (p+X)
    (show Y+X+Z = diag by unfold diag; abel)
  unfold state
  rw [phase_turn (i := 0) (j := 1) (k := 2) f p rfl,
    phase_turn (i := 1) (j := 2) (k := 0) f (p+X) (show Y+Z+X=diag by unfold diag; abel)]
  rw [phase_turn (i := 1) (j := 0) (k := 2) f (p+X)
    (show Y+X+Z=diag by unfold diag; abel)] at m
  exact l.mul m

theorem north_legal (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    Legal (motion _ E) (north (N := N) A c p) (state A c p) (state A c (p+Y)) := by
  have f := e.comp A.col
  have l := swap_legal (i := 0) (j := 1) (k := 2) h e A p rfl
  have m := swap_legal (i := 2) (j := 1) (k := 0) h e A (p+X+Y)
    (show Z+Y+X=diag by unfold diag; abel)
  rw [phase_turn (i := 1) (j := 0) (k := 2) f p (show Y+X+Z=diag by unfold diag; abel),
    phase_turn (i := 0) (j := 2) (k := 1) f (p+Y) (show X+Z+Y=diag by unfold diag; abel),
    add_right_comm p (basis 1) (basis 0)] at l
  unfold state
  rw [phase_turn (i := 0) (j := 1) (k := 2) f (p+Y) rfl,add_right_comm p Y (basis 0)]
  exact l.mul m

theorem east_diag (e : Cycle N c) (A : Routes R E D) (p : L) :
    east (N := N) A c (p+diag) = east A c p := by
  unfold east
  rw [add_right_comm p diag X,add_right_comm (p+X) diag Y,swap_diag e,swap_diag e]

theorem north_diag (e : Cycle N c) (A : Routes R E D) (p : L) :
    north (N := N) A c (p+diag) = north A c p := by
  unfold north
  rw [add_right_comm p diag X,add_right_comm (p+X) diag Y,swap_diag e,swap_diag e]

theorem state_diag (e : Cycle N c) (A : Routes R E D) (p : L) :
    state (N := N) A c (p+diag) = state A c p :=
  phase_diag (e.comp A.col) p 0 1

omit [NeZero N] in
theorem swap_translate {b : L → C} (A : Routes R E D) (g : L) (h : ∀ p, b (p+g) = c p)
    (p : L) (i j : Fin 3) :
    swap (N := N) A b (p+g) i j = spin (height N g) (swap A c p i j) := by
  rw [swap,swap,spin_column,map_add,add_right_comm _ 1]
  congr 1
  funext n
  simp only [cell,add_right_comm _ g (basis i),add_right_comm _ g (basis j),
    add_right_comm _ g (drift n),h]

omit [NeZero N] in
theorem east_translate {b : L → C} (A : Routes R E D) (g : L) (h : ∀ p, b (p+g) = c p)
    (p : L) : east (N := N) A b (p+g) = spin (height N g) (east A c p) := by
  unfold east
  rw [add_right_comm p g X,add_right_comm (p+X) g Y,map_mul,swap_translate A g h,swap_translate A g h]

omit [NeZero N] in
theorem north_translate {b : L → C} (A : Routes R E D) (g : L) (h : ∀ p, b (p+g) = c p)
    (p : L) : north (N := N) A b (p+g) = spin (height N g) (north A c p) := by
  unfold north
  rw [add_right_comm p g X,add_right_comm (p+X) g Y,map_mul,swap_translate A g h,swap_translate A g h]

omit [NeZero N] in
theorem line_translate {b : L → V} {u : RingSite N → V} {f : L → V}
    (g : L) (h : ∀ p, b (p+g) = f p) (l : Line f u p) :
    Line b (roll (height N g) u) (p+g) := by
  intro n
  rw [roll,map_add,add_right_comm _ (height N g),add_sub_cancel_right,l n,
    add_right_comm p g,h]

theorem state_translate {b : L → C} (A : Routes R E D) (g : L) (h : ∀ p, b (p+g) = c p)
    (p : L) : state (N := N) A b (p+g) = roll (height N g) (state A c p) := by
  have l := phase_reads (N := N) (A.col ∘ c) p 0 1
  have e (p : L) : (A.col ∘ b) (p+g) = (A.col ∘ c) p := congrArg _ (h p)
  symm
  apply phase_eq
  rw [add_right_comm p g (basis 0),add_right_comm (p+basis 0) g (basis 1)]
  exact ⟨line_translate g e l.first,line_translate g e l.second,line_translate g e l.third⟩

end

end Ribbon
end OrientedLatticeShift
