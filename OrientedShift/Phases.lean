import OrientedShift.Markers
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set Filter OrientedLatticeShift.Grid
open scoped Topology Fin.CommRing

namespace OrientedLatticeShift
namespace Phases

noncomputable section
variable {d : ℕ}

/- At scale n, replace the slow correction to the affine height by a constant
near each marker. The cap has the desired slope, so taking minima and maxima
preserves the slope bound. -/

def rad : ℕ → ℕ
  | 0 => 32
  | n+1 => 64 * rad n

theorem rad_gt (n : ℕ) : n < rad n := by
  induction n with
  | zero => simp [rad]
  | succ n ih => rw [rad]; omega

theorem rad_pos (n : ℕ) : 0 < rad n := lt_of_le_of_lt (Nat.zero_le _) (rad_gt _)

def slope (n : ℕ) : ℚ := 8 / (rad n : ℚ)

theorem slope_pos (n : ℕ) : 0 < slope n := by
  have h := rad_pos n
  unfold slope
  positivity

theorem slope_rad (n : ℕ) : slope n * (rad n : ℚ) = 8 :=
  div_mul_cancel₀ _ (by exact_mod_cast (rad_pos n).ne')

theorem slope_step (n : ℕ) : 64 * slope (n+1) = slope n := by
  unfold slope
  rw [rad]
  push_cast
  have h : (rad n : ℚ) ≠ 0 := by exact_mod_cast (rad_pos n).ne'
  field_simp

def Slow (n : ℕ) (f : Lattice d → ℚ) : Prop :=
  ∀ g h, f g ≤ f h + 2 * slope n * δ g h

def drift (g : Lattice d) : ℚ := (3 / 2 : ℚ) * ∑ i, (g i : ℚ)

theorem drift_add (g h : Lattice d) : drift (g+h) = drift g + drift h := by
  simp only [drift, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, mul_add]

@[simp] theorem drift_zero : drift (0 : Lattice d) = 0 := by simp [drift]

theorem drift_basis (i : Fin d) : drift (basis i) = 3/2 := by
  simp [drift, basis, apply_ite Int.cast]

theorem δ_basis (i : Fin d) : δ (basis i) 0 ≤ 1 := by
  apply δ_le.mpr
  intro j
  by_cases h : j = i <;> simp [basis,h]

def index (f : Lattice d → ℚ) (m : Lattice d) : ℤ :=
  ⌊(f m + drift m - 1) / 5⌋

def plateau (f : Lattice d → ℚ) (m : Lattice d) : ℚ :=
  5 * index f m - drift m

theorem plateau_bound (f : Lattice d → ℚ) (m : Lattice d) :
    f m - 6 ≤ plateau f m ∧ plateau f m ≤ f m - 1 := by
  unfold plateau index
  have h := Int.floor_le ((f m + drift m - 1) / 5)
  have h' := Int.lt_floor_add_one ((f m + drift m - 1) / 5)
  constructor <;> linarith

def trim (n : ℕ) (f : Lattice d → ℚ) (m g : Lattice d) : ℚ :=
  max (f g - 32 + slope n * δ g m) (min (f g) (plateau f m))

theorem trim_inside {n : ℕ} {g m : Lattice d} (h : δ g m ≤ 4 * rad n)
    (f : Lattice d → ℚ) : trim n f m g ≤ f g := by
  have he : (δ g m : ℚ) ≤ 4 * (rad n : ℚ) := by exact_mod_cast h
  apply max_le _ (min_le_left _ _)
  linarith [mul_le_mul_of_nonneg_left he (slope_pos n).le,slope_rad n]

theorem trim_outside {n : ℕ} {g m : Lattice d} (h : 4 * rad n ≤ δ g m)
    (f : Lattice d → ℚ) : f g ≤ trim n f m g := by
  have he : 4 * (rad n : ℚ) ≤ δ g m := by exact_mod_cast h
  apply le_trans _ (le_max_left _ _)
  linarith [mul_le_mul_of_nonneg_left he (slope_pos n).le,slope_rad n]

theorem trim_core {n : ℕ} {f : Lattice d → ℚ} (hf : Slow (n+1) f)
    {g m : Lattice d} (h : δ g m ≤ 3 * rad n) :
    trim n f m g = plateau f m := by
  have he : (δ g m : ℚ) ≤ 3 * (rad n : ℚ) := by exact_mod_cast h
  have h₁ : slope n * δ g m ≤ 24 := by
    linarith [mul_le_mul_of_nonneg_left he (slope_pos n).le,slope_rad n]
  have h₂ : 2 * slope (n+1) * δ g m ≤ 1 := by
    rw [← slope_step n] at h₁
    linarith
  have hm := hf m g
  rw [δ_comm] at hm
  obtain ⟨hlo,hhi⟩ := plateau_bound f m
  unfold trim
  rw [min_eq_right (by linarith : plateau f m ≤ f g)]
  exact max_eq_right (by linarith [hf g m])

theorem slow_weaken {n : ℕ} {f : Lattice d → ℚ} (hf : Slow (n+1) f) (g h : Lattice d) :
    f g ≤ f h + slope n * δ g h := by
  apply le_trans (hf g h)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [slope_step n,slope_pos (n+1)]

theorem trim_slow {n : ℕ} {f : Lattice d → ℚ} (hf : Slow (n+1) f)
    (m : Lattice d) : Slow n (trim n f m) := by
  intro g h
  have he : (δ g m : ℚ) ≤ (δ g h : ℚ) + δ h m := by
    exact_mod_cast δ_triangle g h m
  have hs : 0 ≤ 2 * slope n * δ g h := by have := slope_pos n; positivity
  unfold trim
  apply max_le
  · apply le_trans _ (add_le_add_left (le_max_left _ _) _)
    linarith [slow_weaken hf g h,mul_le_mul_of_nonneg_left he (slope_pos n).le]
  · apply le_trans _ (add_le_add_left (le_max_right _ _) _)
    rw [← min_add_add_right]
    apply le_min
    · exact (min_le_left _ _).trans (by linarith [slow_weaken hf g h])
    · exact (min_le_right _ _).trans (le_add_of_nonneg_right hs)

/-- One color class of markers at all scales. -/
structure System (d : ℕ) where
  M : ℕ → Set (FreePart d)
  clop : ∀ n, IsClopen (M n)
  sep : ∀ n, Apart (10 * rad n) (M n)

variable (S : System d)

def Hit (x : FreePart d) (n : ℕ) (g m : Lattice d) : Prop :=
  δ g m ≤ 4 * rad n ∧ translate m x ∈ S.M n

theorem unique_hit {S : System d} {x : FreePart d} {n : ℕ} {g m k : Lattice d}
    (hm : Hit S x n g m) (hk : Hit S x n g k) : m = k := by
  apply apart_pair (S.sep n) hm.2 hk.2
  have h := δ_triangle m g k
  rw [δ_comm m g] at h
  have := hm.1
  have := hk.1
  omega

open Classical in
def reset (x : FreePart d) (n : ℕ) (f : Lattice d → ℚ) (g : Lattice d) : ℚ :=
  if h : ∃ m, Hit S x n g m then trim n f h.choose g else f g

variable {S}
variable {x : FreePart d} {n : ℕ} {f : Lattice d → ℚ} {g m : Lattice d}

theorem reset_hit (hm : Hit S x n g m) (f : Lattice d → ℚ) :
    reset S x n f g = trim n f m g := by
  have e : ∃ t, Hit S x n g t := ⟨m,hm⟩
  rw [reset,dif_pos e, unique_hit e.choose_spec hm]

theorem reset_miss (hm : ¬∃ m, Hit S x n g m) (f : Lattice d → ℚ) :
    reset S x n f g = f g := by rw [reset,dif_neg hm]

theorem reset_le (S : System d) (x : FreePart d) (n : ℕ) (f : Lattice d → ℚ)
    (g : Lattice d) : reset S x n f g ≤ f g := by
  unfold reset
  split
  next h => exact trim_inside h.choose_spec.1 _
  next => exact le_refl _

theorem reset_slow (S : System d) (x : FreePart d) (hf : Slow (n+1) f) :
    Slow n (reset S x n f) := by
  intro g h
  by_cases he : ∃ m, Hit S x n h m
  · obtain ⟨m,hm⟩ := he
    rw [reset_hit hm]
    apply le_trans _ (trim_slow hf m g h)
    by_cases hg : δ g m ≤ 4 * rad n
    · exact le_of_eq (reset_hit (show Hit S x n g m from ⟨hg,hm.2⟩) _)
    exact (reset_le _ _ _ _ _).trans (trim_outside (le_of_not_ge hg) _)
  · rw [reset_miss he]
    have hp : 0 ≤ slope n * δ g h := by have := slope_pos n; positivity
    exact (reset_le _ _ _ _ _).trans (by linarith [slow_weaken hf g h])

theorem reset_core (hf : Slow (n+1) f) (hm : translate m x ∈ S.M n)
    (hg : δ g m ≤ 3 * rad n) : reset S x n f g = plateau f m := by
  rw [reset_hit (show Hit S x n g m from ⟨by omega,hm⟩)]
  exact trim_core hf hg

/-- Apply layers n−1 down to 0, in that order. -/
def descend (S : System d) (x : FreePart d) : ℕ → (Lattice d → ℚ) → Lattice d → ℚ
  | 0, f => f
  | n + 1, f => descend S x n (reset S x n f)

theorem descend_slow (S : System d) (x : FreePart d) (hf : Slow n f) :
    Slow 0 (descend S x n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih (reset_slow S x hf)

/-- A finite construction can be split at any intermediate layer. -/
theorem split_levels (S : System d) (x : FreePart d) {N : ℕ} (hN : n ≤ N)
    (hf : Slow N f) :
    ∃ p, Slow n p ∧ descend S x N f = descend S x n p := by
  induction N,hN using Nat.le_induction generalizing f with
  | base => exact ⟨f,hf,rfl⟩
  | succ N _ ih => exact ih (reset_slow S x hf)

def tint (f : Lattice d → ℚ) (g : Lattice d) : Fin 5 :=
  Int.cast ⌊f g + drift g⌋

theorem tint_arc (hf : Slow 0 f) (i : Fin d) : P5 (tint f 0) (tint f (basis i)) := by
  have hs : slope 0 = 1/4 := by norm_num [slope,rad]
  have hu := hf (basis i) 0
  have hl := hf 0 (basis i)
  rw [δ_comm] at hl
  rw [hs] at hu hl
  have hb : (δ (basis i) 0 : ℚ) ≤ 1 := by exact_mod_cast δ_basis i
  have hlo : ⌊f 0⌋ + 1 ≤ ⌊f (basis i) + 3/2⌋ := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)
  have hhi : ⌊f (basis i) + 3/2⌋ ≤ ⌊f 0⌋ + 2 := by
    rw [← Int.floor_add_intCast (f 0) 2]
    exact Int.floor_mono (by push_cast; linarith)
  unfold tint
  rw [drift_zero,add_zero,drift_basis]
  have he : ⌊f (basis i) + 3/2⌋ = ⌊f 0⌋ + 1 ∨
      ⌊f (basis i) + 3/2⌋ = ⌊f 0⌋ + 2 := by omega
  rcases he with e|e
  · left
    rw [e,Int.cast_add,Int.cast_one]
  · right
    rw [e,Int.cast_add,Int.cast_ofNat]

def chart (S : System d) (x : FreePart d) (N : ℕ) : Lattice d → ℚ :=
  descend S x N (fun _ => 0)

def approx (S : System d) (N : ℕ) (x : FreePart d) : Fin 5 :=
  tint (chart S x N) 0

theorem zero_slow (n : ℕ) : Slow (d := d) n (fun _ => 0) := by
  intro g h
  have := slope_pos n
  rw [zero_add]
  positivity

def bias (t : Lattice d) (k : ℤ) : ℚ := 5 * (k : ℚ) - drift t

theorem plateau_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (e : p (m+t) = q m + bias t k) :
    plateau p (m+t) = plateau q m + bias t k := by
  have ei : index p (m+t) = index q m + k := by
    unfold index
    rw [e,drift_add,← Int.floor_add_intCast]
    congr 1
    unfold bias
    ring
  unfold plateau
  rw [ei,drift_add,Int.cast_add]
  unfold bias
  ring

theorem trim_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (em : p (m+t) = q m + bias t k) (eg : p (g+t) = q g + bias t k) :
    trim n p (m+t) (g+t) = trim n q m g + bias t k := by
  unfold trim
  rw [eg, plateau_shift em,δ_add,min_add_add_right,
    show q g + bias t k - 32 + slope n * (δ g m : ℚ) =
      q g - 32 + slope n * (δ g m : ℚ) + bias t k by ring, max_add_add_right]

theorem hit_shift (t : Lattice d) :
    Hit S (translate t x) n g m ↔ Hit S x n (g+t) (m+t) := by
  simp only [Hit,δ_add,tr_add]

theorem reset_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (he : ∀ u, δ u 0 ≤ rad (n+1) → p (u+t) = q u + bias t k)
    (hg : δ g 0 ≤ rad n) :
    reset S x n p (g+t) = reset S (translate t x) n q g + bias t k := by
  have eg := he g (by rw [rad]; omega)
  by_cases hm : ∃ m, Hit S (translate t x) n g m
  · obtain ⟨m,hm⟩ := hm
    have em := he m (by
      rw [rad]
      have hh := hm.1
      have ht := δ_triangle m g 0
      rw [δ_comm m g] at ht
      omega)
    rw [reset_hit ((hit_shift t).mp hm),reset_hit hm,trim_shift em eg]
  · have hm' : ¬∃ m, Hit S x n (g+t) m := by
      rintro ⟨m,h⟩
      apply hm
      exact ⟨m-t,(hit_shift t).mpr (by rw [sub_add_cancel]; exact h)⟩
    rw [reset_miss hm',reset_miss hm,eg]

theorem descend_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (he : ∀ u, δ u 0 ≤ rad n → p (u+t) = q u + bias t k) :
    descend S x n p t = descend S (translate t x) n q 0 + bias t k := by
  induction n generalizing p q with
  | zero => simpa [descend] using he 0 (by simp)
  | succ n ih =>
    rw [descend,descend]
    exact ih (fun _ h => reset_shift he h)

theorem tint_shift {p q : Lattice d → ℚ} {t : Lattice d} {k : ℤ}
    (he : p t = q 0 + bias t k) : tint p t = tint q 0 := by
  unfold tint
  rw [drift_zero,add_zero,he,show q 0 + bias t k + drift t = q 0 + ↑(5*k) by
    unfold bias
    push_cast
    ring, Int.floor_add_intCast,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  rw [show (5 : Fin 5) = 0 by decide,zero_mul,add_zero]

/-- Inside one large plateau the two charts differ by a change of origin
and an integral multiple of five. This persists through all smaller scales. -/
theorem agree {t : Lattice d} (ht : δ t 0 ≤ 1)
    (hm : translate m x ∈ S.M n) (hnear : δ 0 m + 1 ≤ 2 * rad n)
    {N K : ℕ} (hN : n < N) (hK : n < K) :
    tint (chart S x N) t = approx S K (translate t x) := by
  obtain ⟨p,hp,ep⟩ := split_levels S x (show n+1 ≤ N from hN) (zero_slow N)
  obtain ⟨q,hq,eq⟩ := split_levels S (translate t x) (show n+1 ≤ K from hK) (zero_slow K)
  unfold approx chart
  rw [ep,eq,descend,descend]
  apply tint_shift (k := index p m - index q (m-t))
  apply descend_shift
  intro u hu
  have hdist : δ (u+t) m ≤ 3 * rad n := by
    have hd := δ_triangle (u+t) t m
    have hd' := δ_triangle t 0 m
    rw [show δ (u+t) t = δ u 0 by simpa using δ_add u 0 t] at hd
    omega
  have hdist' : δ u (m-t) ≤ 3 * rad n := by
    rw [← δ_add u (m-t) t,sub_add_cancel]
    exact hdist
  have hm' : translate (m-t) (translate t x) ∈ S.M n := by
    rw [tr_add,sub_add_cancel]
    exact hm
  rw [reset_core hp hm hdist, reset_core hq hm' hdist']
  unfold bias plateau
  have e : drift (m-t) + drift t = drift m := by rw [← drift_add,sub_add_cancel]
  rw [Int.cast_sub]
  linarith

/-- This property is orbit invariant because the witnessing origin may vary. -/
def Good (S : System d) (x : FreePart d) : Prop :=
  ∃ t : Lattice d, ∀ b : ℕ, ∃ n, b ≤ n ∧ translate t x ∈ near (rad n) (S.M n)

theorem good_shift (t : Lattice d) (hx : Good S x) : Good S (translate t x) := by
  obtain ⟨g,hg⟩ := hx
  exact ⟨g-t,by rw [tr_add,sub_add_cancel]; exact hg⟩

theorem good_marker (hx : Good S x) :
    ∃ n m, translate m x ∈ S.M n ∧ δ 0 m + 1 ≤ 2 * rad n := by
  obtain ⟨g,hg⟩ := hx
  obtain ⟨n,hn,hc⟩ := hg (δ 0 g)
  obtain ⟨v,hv,hm⟩ := near_iff.mp hc
  rw [tr_add] at hm
  refine ⟨n,v+g,hm,?_⟩
  have hh := δ_triangle 0 g (v+g)
  rw [show δ g (v+g) = δ v 0 by
    rw [δ_comm]; simpa using δ_add v 0 g] at hh
  have := rad_gt n
  omega

theorem stable (hx : Good S x) :
    ∃ a : Fin 5, ∃ b : ℕ, ∀ N, b ≤ N → approx S N x = a := by
  obtain ⟨n,m,hm,he⟩ := good_marker hx
  refine ⟨approx S (n+1) x,n+1,?_⟩
  intro N hN
  simpa [approx] using agree (t := 0) (by simp) hm he hN (Nat.lt_succ_self n)

end
end Phases
end OrientedLatticeShift
