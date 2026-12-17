import OrientedShift.Triangles

/-! Integration of the two transverse edge labels. A potential on the
integer grid is obtained by solving the horizontal and vertical
recurrences. Its value is constant on translates of the diagonal. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites

noncomputable section

section Grid
variable {G' : Type} [Group G']

def forwards (f : ℤ → G') : ℕ → G'
  | 0 => 1
  | n+1 => forwards f n * f n

def integrate (f : ℤ → G') : ℤ → G'
  | .ofNat n => forwards f n
  | .negSucc n => forwards (fun j => (f (-j-1))⁻¹) (n+1)

@[simp] theorem integrate_zero (f : ℤ → G') : integrate f 0 = 1 := rfl

theorem integrate_step (f : ℤ → G') (m : ℤ) :
    integrate f (m+1) = integrate f m * f m := by
  cases m with
  | ofNat n => rfl
  | negSucc n =>
    have he : Int.negSucc n + 1 = -(n : ℤ) := by omega
    rw [he]
    have eq : integrate f (-(n : ℤ)) = forwards (fun j => (f (-j-1))⁻¹) n := by
      cases n <;> rfl
    rw [eq,integrate,forwards,show -(n:ℤ)-1 = Int.negSucc n by omega,
      inv_mul_cancel_right]

theorem all_int {P : ℤ → Prop} (h : ∀ n, P n ↔ P (n+1)) (b : ℤ) (e : P b) (m : ℤ) :
    P m := by
  refine Int.inductionOn' m b e (fun k _ => (h k).mp) ?_
  intro k _ q
  exact (h (k-1)).mpr (by rwa [sub_add_cancel])

def grid (f g : ℤ → ℤ → G') (x y : ℤ) := integrate (fun t => f t 0) x * integrate (g x) y

theorem grid_up (f g : ℤ → ℤ → G') (x y : ℤ) :
    grid f g x (y+1) = grid f g x y * g x y := by
  rw [grid,grid,integrate_step,mul_assoc]

theorem grid_right {f g : ℤ → ℤ → G'}
    (h : ∀ x y, f x y * g (x+1) y = g x y * f x (y+1)) (x y : ℤ) :
    grid f g (x+1) y = grid f g x y * f x y := by
  refine all_int (P := fun t => grid f g (x+1) t = grid f g x t * f x t) ?_ 0 ?_ y
  · intro k
    rw [grid_up,grid_up,mul_assoc,← h,← mul_assoc,mul_left_inj]
  simp [grid,integrate_step]

end Grid

def u₁ (p : L) := p 0 - p 2
def u₂ (p : L) := p 1 - p 2
def point (a b : ℤ) : L := a • X + b • Y

@[simp] theorem u₁_add (p q : L) : u₁ (p+q) = u₁ p + u₁ q := by simp [u₁]; omega
@[simp] theorem u₂_add (p q : L) : u₂ (p+q) = u₂ p + u₂ q := by simp [u₂]; omega
@[simp] theorem u₁_sub (p q : L) : u₁ (p-q) = u₁ p - u₁ q := by simp [u₁]; omega
@[simp] theorem u₂_sub (p q : L) : u₂ (p-q) = u₂ p - u₂ q := by simp [u₂]; omega
@[simp] theorem u₁_X : u₁ X = 1 := rfl
@[simp] theorem u₂_X : u₂ X = 0 := rfl
@[simp] theorem u₁_Y : u₁ Y = 0 := rfl
@[simp] theorem u₂_Y : u₂ Y = 1 := rfl
@[simp] theorem u₁_Z : u₁ Z = -1 := rfl
@[simp] theorem u₂_Z : u₂ Z = -1 := rfl
@[simp] theorem u₁_diag : u₁ diag = 0 := by simp [u₁]
@[simp] theorem u₂_diag : u₂ diag = 0 := by simp [u₂]
@[simp] theorem point_right (a b : ℤ) : point (a+1) b = point a b + X := by
  simp only [point,add_smul,one_smul]; abel
@[simp] theorem point_up (a b : ℤ) : point a (b+1) = point a b + Y := by
  simp only [point,add_smul,one_smul]; abel
@[simp] theorem u₁_point (a b : ℤ) : u₁ (point a b) = a := by simp [point,u₁,X,Y,basis]
@[simp] theorem u₂_point (a b : ℤ) : u₂ (point a b) = b := by simp [point,u₂,X,Y,basis]

theorem recover (p : L) : point (u₁ p) (u₂ p) + p 2 • diag = p := by
  ext i
  fin_cases i <;> simp [u₁,u₂,point,X,Y,basis]

theorem along_diag {A : Type} {f : L → A} (h : ∀ p, f (p+diag) = f p) (p : L) :
    f (point (u₁ p) (u₂ p)) = f p := by
  let q := point (u₁ p) (u₂ p)
  have l (n : ℤ) : f (q+n • diag) = f q := by
    refine all_int (P := fun t => f (q+t • diag) = f q) ?_ 0 (by simp) n
    intro t
    rw [add_smul,one_smul,← add_assoc,h]
  have := l (p 2)
  unfold q at this
  rw [recover] at this
  exact this.symm

theorem all_points {P : L → Prop} (h : P 0)
    (e : ∀ p, P p ↔ P (p+X)) (f : ∀ p, P p ↔ P (p+Y)) (g : ∀ p, P p ↔ P (p+diag))
    (p : L) : P p := by
  rw [← along_diag (f := P) (fun q => propext (g q).symm) p]
  apply all_int (P := fun t => P (point (u₁ p) t)) (fun t => by rw [point_up,← f]) 0
  apply all_int (P := fun t => P (point t 0)) (fun t => by rw [point_right,← e]) 0
  simpa [point] using h

variable {N D : ℕ} {C V : Type} {E : Network V} {R : C → C → Prop}
  {c b : L → C}

def potential (A : Routes R E D) (c : L → C) (p : L) : B (RingSite N) E :=
  grid (fun x y => east A c (point x y)) (fun x y => north A c (point x y)) (u₁ p) (u₂ p)

@[simp] theorem pot_zero (A : Routes R E D) (c : L → C) : potential (N := N) A c 0 = 1 := by
  simp [potential,u₁,u₂,grid]

@[simp] theorem pot_diag (A : Routes R E D) (c : L → C) (p : L) :
    potential (N := N) A c (p+diag) = potential A c p := by simp [potential]

variable [NeZero N]

theorem pot_east (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    potential (N := N) A c (p+X) = potential A c p * east A c p := by
  unfold potential
  rw [u₁_add,u₂_add,u₁_X,u₂_X,add_zero,grid_right]
  · rw [along_diag (east_diag e A) p]
  intro a b
  rw [point_right,point_up]
  exact flat h e A _

theorem pot_north (e : Cycle N c) (A : Routes R E D) (p : L) :
    potential (N := N) A c (p+Y) = potential A c p * north A c p := by
  unfold potential
  rw [u₁_add,u₂_add,u₁_Y,u₂_Y,add_zero,grid_up,along_diag (north_diag e A) p]

theorem pot_westDown (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    potential (N := N) A c (p+Z) = potential A c p * westDown A c p := by
  let q := p-X-Y
  have f : q+X+Y = p := by unfold q; abel
  have l : q+diag = p+Z := by unfold diag q; abel
  have eq : potential (N := N) A c (q+X+Y) * westDown A c (q+X+Y) = potential A c q := by
    rw [pot_north e,pot_east h e,mul_assoc,mul_assoc,← mul_assoc (east A c q),triangle h,mul_one]
  rw [f,← pot_diag A c q,l] at eq
  exact eq.symm

theorem pot_bound (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D)
    (i : Fin 3) (m : ℕ) : len (potential (N := N) A c (m • basis i)) ≤ m*(2*N*D) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul,Nat.succ_mul m]
    fin_cases i
    · change len (potential (N := N) A c (m • X + X)) ≤ _
      rw [pot_east h e]; exact (len_mul _ _).trans (Nat.add_le_add ih (east_bound h _ _))
    · change len (potential (N := N) A c (m • Y + Y)) ≤ _
      rw [pot_north e]; exact (len_mul _ _).trans (Nat.add_le_add ih (north_bound h _ _))
    change len (potential (N := N) A c (m • Z + Z)) ≤ _
    rw [pot_westDown h e]
    exact (len_mul _ _).trans (Nat.add_le_add ih (westDown_bound h _ _))

theorem legal_extend {K S : Type} [Alphabet K] {M : Motion K S} {g k : G K}
    {x y z : S} (p : Legal M k y z) : Legal M g x y ↔ Legal M (g*k) x z := by
  exact ⟨fun h => h.mul p,fun h => by simpa using h.mul p.inv⟩

theorem pot_legal (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D) (p : L) :
    Legal (motion _ E) (potential (N := N) A c p) (state A c 0) (state A c p) := by
  refine all_points (P := fun q => Legal (motion _ E) (potential (N := N) A c q)
    (state A c 0) (state A c q)) (by simp) ?_ ?_ ?_ p
  · intro q; rw [pot_east h e]; exact legal_extend (east_legal h e _ _)
  · intro q; rw [pot_north e]; exact legal_extend (north_legal h e _ _)
  intro q; rw [pot_diag,state_diag e]

theorem pot_translate (h : LegalColor R c) (e : Cycle N c) (A : Routes R E D)
    (g : L) (s : ∀ q, b (q+g) = c q) (p : L) :
    potential (N := N) A b (p+g) = potential A b g * spin (height N g) (potential A c p) := by
  have inv (q : L) : b q = c (q-g) := by simpa using s (q-g)
  have h' : LegalColor R b := by
    intro q i
    rw [inv,inv,add_sub_right_comm]; exact h _ _
  have e' : Cycle N b := by
    intro q
    rw [inv,inv,add_sub_right_comm,e _]
  refine all_points (P := fun p => potential (N := N) A b (p+g) =
    potential A b g * spin (height N g) (potential A c p)) (by simp) ?_ ?_ ?_ p
  · intro q
    rw [add_right_comm q X g,pot_east h' e',pot_east h e,map_mul,
      east_translate A g s,← mul_assoc,mul_left_inj]
  · intro q
    rw [add_right_comm q Y g,pot_north e',pot_north e,map_mul,
      north_translate A g s,← mul_assoc,mul_left_inj]
  intro q; rw [add_right_comm q diag g,pot_diag,pot_diag]

end

end Ribbon
end OrientedLatticeShift
