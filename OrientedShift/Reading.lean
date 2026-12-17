import OrientedShift.Parallel
import Definitions.Def_OrientedLatticeShift

/-! Reading a periodic path with successive positive steps in the
three coordinate directions. Its translates have three phases. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites

noncomputable section

abbrev L := Lattice 3
abbrev X : L := basis 0
abbrev Y : L := basis 1
abbrev Z : L := basis 2
def diag := X+Y+Z

@[simp] theorem diag_val (i : Fin 3) : diag i = 1 := by
  fin_cases i <;> simp [diag,X,Y,Z,basis]

def height (N : ℕ) : L →+ RingSite N where
  toFun g := ((g 0 + g 1 + g 2 : ℤ) : RingSite N)
  map_zero' := by simp
  map_add' g h := by simp; abel

variable {N D : ℕ} {C V : Type} {E : Network V} {R : C → C → Prop}
  {p q r : L} {c : L → C} {i j k : Fin 3}

@[simp] theorem height_step (N : ℕ) (i : Fin 3) : height N (basis i) = 1 := by
  fin_cases i <;> simp [height,basis]

@[simp] theorem height_diag (N : ℕ) : height N diag = 3 := by
  simp only [diag,X,Y,Z,map_add,height_step]
  ring

def drift (n : Fin N) : L := n.val • diag

def Cycle (N : ℕ) (c : L → C) : Prop := ∀ p, c (p + N • diag) = c p

def LegalColor (R : C → C → Prop) (c : L → C) := ∀ p : L, ∀ i : Fin 3, R (c p) (c (p+basis i))

theorem drift_step (n : Fin N) (p a : L) : p+a+drift n = p+drift n+a := add_right_comm _ _ _

variable [NeZero N]

theorem Cycle.shift (e : Cycle N c) (p : L) (n : Fin N) :
    c (p+diag+drift n) = c (p+drift (n+1)) := by
  unfold drift
  rw [add_assoc p diag,← succ_nsmul']
  rcases next_index n with a|⟨a,b⟩
  · rw [a]
  rw [a,b,zero_smul,add_zero,e p]

omit [NeZero N] in
theorem Cycle.comp {V : Type} (e : Cycle N c) (f : C → V) : Cycle N (f ∘ c) :=
  fun p => congrArg f (e p)

def Line (c : L → V) (u : RingSite N → V) (p : L) :=
  ∀ n : Fin N, u (height N p + offset n) = c (p+drift n)

variable {u v : RingSite N → V} {f : L → V}

theorem Line.shift (h : Line f u p) (e : Cycle N f) : Line f u (p+diag) := by
  intro n
  rw [map_add,height_diag,e.shift,← h (n+1),offset_next]; congr 1; abel

theorem Line.back (h : Line f u (p+diag)) (e : Cycle N f) : Line f u p := by
  intro i
  obtain ⟨n,rfl⟩ : ∃ n : Fin N, n+1 = i := ⟨i-1,sub_add_cancel _ _⟩
  rw [offset_next,← e.shift,← h n,map_add,height_diag]
  congr 1; abel

omit [NeZero N] in
theorem pick_offset (i : J) (n : Fin N) :
    pick i n = (i.val : RingSite N) + offset n := by
  simp only [pick,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,offset,nsmul_eq_mul,
    mul_comm _ (3 : RingSite N)]

theorem site_cases (s t : RingSite N) :
    ∃ n : Fin N, t = s+offset n ∨ t = s+1+offset n ∨ t = s+1+1+offset n := by
  obtain ⟨n,h⟩ := repr_site (t-s)
  rw [pick_offset] at h
  have e : t = s + ((lane N (t-s)).val : RingSite N) + offset n := by
    rw [add_assoc,h,add_sub_cancel]
  have l := ZMod.val_lt (lane N (t-s))
  refine ⟨n,?_⟩
  generalize (lane N (t-s)).val = k at l e
  rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
  · left; simpa using e
  · right; left; simpa using e
  right; right; rw [Nat.cast_ofNat] at e
  rw [add_assoc s 1 1,one_add_one_eq_two,e]

structure Lines (c : L → V) (u : RingSite N → V) (p q r : L) : Prop where
  first : Line c u p
  second : Line c u q
  third : Line c u r

theorem Lines.rotate (h : Lines f u p q r) (e : Cycle N f) :
    Lines f u q r (p+diag) := ⟨h.second,h.third,h.first.shift e⟩

theorem Lines.rotate_back (h : Lines f u q r (p+diag)) (e : Cycle N f) :
    Lines f u p q r := ⟨h.third.back e,h.first,h.second⟩

theorem Lines.split (h : Lines f u p q r)
    (h₁ : height N q = height N p + 1) (h₂ : height N r = height N q + 1)
    (t : RingSite N) :
    ∃ n : Fin N, (t = height N p+offset n ∧ u t = f (p+drift n)) ∨
      (t = height N q+offset n ∧ u t = f (q+drift n)) ∨
      (t = height N r+offset n ∧ u t = f (r+drift n)) := by
  obtain ⟨n,e⟩ := site_cases (height N p) t
  refine ⟨n,?_⟩
  rcases e with rfl|rfl|rfl
  · exact .inl ⟨rfl,h.first _⟩
  · rw [← h₁]; exact .inr (.inl ⟨rfl,h.second _⟩)
  rw [← h₁,← h₂]; exact .inr (.inr ⟨rfl,h.third _⟩)

theorem Lines.unique (h : Lines f u p q r) (g : Lines f v p q r)
    (h₁ : height N q = height N p + 1) (h₂ : height N r = height N q + 1) : u = v := by
  ext t
  obtain ⟨n,e⟩ := h.split h₁ h₂ t
  rcases e with ⟨rfl,l⟩|⟨rfl,l⟩|⟨rfl,l⟩
  · exact l.trans (g.first _).symm
  · exact l.trans (g.second _).symm
  exact l.trans (g.third _).symm

theorem make_lines (f : L → V) (p q r : L)
    (h₁ : height N q = height N p + 1) (h₂ : height N r = height N q + 1) :
    ∃ u : RingSite N → V, Lines f u p q r := by
  choose idx hi using (fun t : RingSite N => repr_site t)
  have eq (i : J) (n : Fin N) : idx (pick i n) = n := by
    apply pick_inj i
    simpa only [lane_pick] using hi (pick i n)
  let base (i : J) := if i = 0 then p else if i = 1 then q else r
  let u (t : RingSite N) := f (base (lane N (t-height N p)) + drift (idx (t-height N p)))
  have read (i : J) (n : Fin N) :
      u (height N p + pick i n) = f (base i + drift n) := by
    simp only [u,add_sub_cancel_left,lane_pick,eq]
  refine ⟨u,⟨?_,?_,?_⟩⟩
  · intro n
    simpa [pick_offset,base] using read 0 n
  · intro n
    rw [h₁,add_assoc]
    have h := read 1 n
    rw [pick_offset,show (1:J).val = 1 by decide,Nat.cast_one] at h
    exact h
  intro n
  rw [h₂,h₁,add_assoc (height N p) 1 1,one_add_one_eq_two,add_assoc]
  have h := read 2 n
  rw [pick_offset,show (2:J).val = 2 by decide,Nat.cast_ofNat] at h
  exact h

def phase (f : L → V) (p : L) (i j : Fin 3) : RingSite N → V :=
  (make_lines (N := N) f p (p+basis i) (p+basis i+basis j) (by simp) (by simp)).choose

theorem phase_reads (f : L → V) (p : L) (i j : Fin 3) :
    Lines f (phase (N := N) f p i j) p (p+basis i) (p+basis i+basis j) :=
  (make_lines f p _ _ (by simp) (by simp)).choose_spec

theorem phase_eq (h : Lines f u p (p+basis i) (p+basis i+basis j)) :
    u = phase f p i j := h.unique (phase_reads _ _ _ _) (by simp) (by simp)

theorem phase_turn (e : Cycle N f) (p : L)
    (sum : basis i+basis j+basis k = diag) :
    phase (N := N) f p i j = phase f (p+basis i) j k := by
  apply phase_eq
  have h := (phase_reads (N := N) f p i j).rotate e
  rw [show p+basis i+basis j+basis k = p+diag by rw [← sum]; abel]
  exact h

theorem phase_diag (e : Cycle N f) (p : L) (i j : Fin 3) :
    phase (N := N) f (p+diag) i j = phase f p i j := by
  symm
  apply phase_eq
  have h := phase_reads (N := N) f p i j
  rw [add_right_comm p diag (basis i),add_right_comm (p+basis i) diag (basis j)]
  exact ⟨h.first.shift e,h.second.shift e,h.third.shift e⟩

omit [NeZero N] in
theorem unique_step (c : L → C) (ok : LegalColor R c) (A : Routes R E D)
    (p : L) (i : Fin 3) (n : Fin N) :
    (A.col ∘ c) (p+drift n) ≠ (A.col ∘ c) (p+basis i+drift n) := by
  rw [drift_step]
  exact A.distinct (ok _ _)

omit [NeZero N] in
theorem line_step (h : Line f u p) (g : Line f u (p+basis i))
    (e : ∀ n : Fin N, f (p+drift n) ≠ f (p+basis i+drift n)) (n : Fin N) :
    u (height N p+offset n) ≠ u (height N p+offset n+1) := by
  rw [h n,add_right_comm (height N p) (offset n) 1,← height_step N i,← map_add,g n]
  exact e n

theorem phase_valid (ok : LegalColor R c) (cy : Cycle N c) (A : Routes R E D) (p : L)
    (sum : basis i+basis j+basis k = diag) :
    Valid (phase (N := N) (A.col ∘ c) p i j) := by
  let u := phase (N := N) (A.col ∘ c) p i j
  have h := phase_reads (N := N) (A.col ∘ c) p i j
  have last : Line (A.col ∘ c) u (p+basis i+basis j+basis k) := by
    rw [show p+basis i+basis j+basis k = p+diag by rw [← sum]; abel]
    exact h.first.shift (cy.comp _)
  have good (s : RingSite N) : u s ≠ u (s+1) := by
    obtain ⟨n,e⟩ := h.split (by simp) (by simp) s
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact line_step h.first h.second (unique_step _ ok A _ _) n
    · exact line_step h.second h.third (unique_step _ ok A _ _) n
    exact line_step h.third last (unique_step _ ok A _ _) n
  rintro s t (rfl|rfl)
  · exact (good t).symm
  exact good s

/-- The canonical transverse state uses the order 0,1,2. -/
def state (A : Routes R E D) (c : L → C) (p : L) : RingSite N → V :=
  phase (A.col ∘ c) p 0 1

theorem valid_state (ok : LegalColor R c) (cy : Cycle N c) (A : Routes R E D) (p : L) :
    Valid (state (N := N) A c p) := phase_valid (k := 2) ok cy A p rfl

def cell (A : Routes R E D) (c : L → C) (p : L) (i j : Fin 3) (n : Fin N) :=
  A.path (c (p+drift n)) (c (p+basis i+drift n)) (c (p+basis j+drift n))
    (c (p+basis i+basis j+drift n))

def swap (A : Routes R E D) (c : L → C) (p : L) (i j : Fin 3) :
    B (RingSite N) E := column (height N p+1) (cell A c p i j)

omit [NeZero N] in
theorem diamond (h : LegalColor R c) (p : L) (i j : Fin 3) (n : Fin N) :
    Diamond R (c (p+drift n)) (c (p+basis i+drift n)) (c (p+basis j+drift n))
      (c (p+basis i+basis j+drift n)) := by
  rw [drift_step n p (basis i),drift_step n p (basis j),
    drift_step n (p+basis i) (basis j),drift_step n p (basis i)]
  refine ⟨h _ _,h _ _,h _ _,?_⟩
  rw [add_right_comm (p+drift n)]; exact h _ _

omit [NeZero N] in
theorem swap_bound (h : LegalColor R c) (A : Routes R E D) (p : L) (i j : Fin 3) :
    len (swap (N := N) A c p i j) ≤ N*D :=
  column_len _ _ (fun n => A.bound (diamond h p i j n))

omit [NeZero N] in
theorem swap_inv (h : LegalColor R c) (A : Routes R E D) (p : L) (i j : Fin 3) :
    swap (N := N) A c p j i = (swap A c p i j)⁻¹ := by
  unfold swap
  rw [← column_back]
  congr 1
  funext n
  unfold cell
  rw [add_right_comm p (basis j) (basis i)]
  exact A.rev (diamond h p i j n)

theorem swap_diag (cy : Cycle N c) (A : Routes R E D) (p : L) (i j : Fin 3) :
    swap (N := N) A c (p+diag) i j = swap A c p i j := by
  have e : cell (N := N) A c (p+diag) i j = fun n => cell A c p i j (n+1) := by
    funext n
    unfold cell
    rw [add_right_comm p diag (basis i),add_right_comm p diag (basis j),
      add_right_comm (p+basis i) diag (basis j),cy.shift,cy.shift,cy.shift,cy.shift]
  rw [swap,swap,e,map_add,height_diag,add_right_comm (height N p) 3,column_cycle]

theorem swap_legal (h : LegalColor R c) (cy : Cycle N c) (A : Routes R E D) (p : L)
    (sum : basis i+basis j+basis k = diag) :
    Legal (motion _ E) (swap (N := N) A c p i j)
      (phase (A.col ∘ c) p i j) (phase (A.col ∘ c) p j i) := by
  have b := phase_reads (N := N) (A.col ∘ c) p i j
  have d := phase_reads (N := N) (A.col ∘ c) p j i
  have e := b.second
  have f := d.second
  have g := b.third
  have a := d.third
  rw [add_right_comm p (basis j)] at a
  unfold Line at e f g a
  simp only [map_add,height_step] at e f g a
  apply column_legal _ _ _ _ (phase_valid h cy A p sum)
  · intro n
    rw [e n,f n]; exact A.walk (diamond h p i j n)
  · intro n r hr t ht
    obtain ⟨l,q⟩ := A.avoids (diamond h p i j n) r hr
    rcases ht with ht|rfl
    · have eq : t = height N p+offset n := by
        rw [add_right_comm (height N p) 1] at ht
        exact (add_right_cancel ht).symm
      rw [eq,b.first n]
      exact l
    rw [add_right_comm _ (offset n) 1,g n]
    exact q
  intro t ht
  obtain ⟨n,hs⟩ := site_cases (height N p) t
  rcases hs with rfl|rfl|rfl
  · exact (d.first n).trans (b.first n).symm
  · exact (ht n rfl).elim
  exact (a n).trans (g n).symm

end

end Ribbon
end OrientedLatticeShift
