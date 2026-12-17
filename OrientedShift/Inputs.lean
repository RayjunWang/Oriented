import OrientedShift.Charts
import OrientedShift.Potential
import OrientedShift.Energy

/-! Periodic inputs. At each transverse residue one may choose a separate
phase of a periodic input. Five disjoint three-color palettes suffice to
compare inputs while keeping the local separation rules valid. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites Grid Coding Energy Charts

noncomputable section

variable {N k D : ℕ} {V : Type} {E : Network V} {R : Fin k → Fin k → Prop}

abbrev Index (N : ℕ) := ZMod N × ZMod N
abbrev Label (N : ℕ) := Fin 5 × (Fin 3 → ZMod N)
abbrev Field (N : ℕ) := Index N → Label N

def mix (N : ℕ) : Mixing (Label N) where
  pair a b := a=b ∨ a.1 ≠ b.1
  refl _ := .inl rfl
  symm h := h.imp Eq.symm Ne.symm
  hub a b c d := by
    have e : ∀ i j k l : Fin 5, ∃ t : Fin 5, i ≠ t ∧ j ≠ t ∧ k ≠ t ∧ l ≠ t := by decide
    obtain ⟨t,ha,hb,hc,hd⟩ := e a.1 b.1 c.1 d.1
    exact ⟨(t,0),.inr ha,.inr hb,.inr hc,.inr hd⟩

def index (N : ℕ) : L →+ Index N where
  toFun p := ((u₁ p : ZMod N),(u₂ p : ZMod N))
  map_zero' := by simp [u₁,u₂]
  map_add' p q := by ext <;> simp

@[simp] theorem index_diag (N : ℕ) : index N diag = 0 := by
  change ((u₁ diag : ZMod N),(u₂ diag : ZMod N)) = 0
  simp

def translateLabel (g : L) (a : Label N) : Label N :=
  (a.1,fun i => a.2 i + (g i : ZMod N))

theorem translate_plus (g h : L) (a : Label N) :
    translateLabel g (translateLabel h a) = translateLabel (g+h) a := by
  simp [translateLabel,add_assoc,add_comm]

theorem translate_period (p : L) (a : Label N) : translateLabel (N • p) a = a := by
  ext i <;> simp [translateLabel]

theorem translate_pair {a b : Label N} (g : L) (h : (mix N).pair a b) :
    (mix N).pair (translateLabel g a) (translateLabel g b) := by
  rcases h with rfl|h
  · exact .inl rfl
  exact .inr h

def moveField (g : L) (x : Field N) : Field N :=
  fun i => translateLabel g (x (i-index N g))

def tint (i : Fin 5) (v : Fin 16) : Fin 16 := ⟨3*i.val + v.val % 3,by omega⟩

theorem tint_palette {i j : Fin 5} {u v : Fin 16} (h : tint i u = tint j v) : i = j := by
  have e := congrArg Fin.val h
  simp only [tint] at e
  apply Fin.ext; omega

def shade (s p : L) (a : Label N) : Fin 16 :=
  let j := axis 0 s
  wave N (s j).natAbs (p j - (a.2 j).val)

theorem small_shade (s p : L) (a : Label N) : (shade s p a).val < 3 := by
  simp only [shade,wave]
  split_ifs <;> decide

def ink (s p : L) (a : Label N) := tint a.1 (shade s p a)

def input (x : Field N) : Raw 3 := fun s p => ink s p (x (index N p))

theorem proper_input {S : Label N → Prop} {x : Field N} (hs : (mix N).clique S)
    (hx : Charts.In S x) {r : ℕ} (hr : 2*r ≤ N) : Proper r (input x) := by
  intro s h hb p e
  let a := x (index N p)
  let b := x (index N (p+s))
  have et : tint a.1 (shade s p a) = tint b.1 (shade s (p+s) b) := e
  have eq : a = b := (hs a b (hx _) (hx _)).resolve_right (not_not.mpr (tint_palette et))
  rw [← eq] at et
  have sv : shade s p a = shade s (p+s) a := by
    have l := congrArg Fin.val et
    simp only [tint] at l
    have := small_shade s p a
    have := small_shade s (p+s) a
    apply Fin.ext; omega
  have hh := δ_le.mp hb (axis 0 s)
  rw [Pi.zero_apply] at hh
  unfold shade at sv
  dsimp only [Pi.add_apply] at sv
  rw [add_sub_right_comm] at sv
  exact wave_ne (axis_nonzero 0 h) (show (2:ℤ)*(s (axis 0 s)).natAbs ≤ (N:ℤ) by omega) _ sv

variable [NeZero N]

theorem ink_residue {a b : Label N} {p q : L} (s : L) (e : a.1 = b.1)
    (h : ∀ j, (p j : ZMod N) - a.2 j = (q j : ZMod N) - b.2 j) :
    ink s p a = ink s q b := by
  have m (j : Fin 3) : (p j - (a.2 j).val) % (N:ℤ) = (q j - (b.2 j).val) % (N:ℤ) := by
    rw [← ZMod.val_intCast,← ZMod.val_intCast,Int.cast_sub,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,h]
  simp only [ink,e,shade,wave,m]

theorem input_shift (x : Field N) (g s p : L) :
    input (moveField g x) s (p+g) = input x s p := by
  simp only [input,moveField,map_add,add_sub_cancel_right]
  refine ink_residue s ?_ ?_
  · rfl
  intro j
  simp [translateLabel,add_sub_add_right_eq_sub]

theorem input_diag (x : Field N) (s p : L) :
    input x s (p+N • diag) = input x s p := by
  simp only [input,map_add,map_nsmul,index_diag,smul_zero,add_zero]
  refine ink_residue s ?_ ?_
  · rfl
  intro j; simp

def paint (F : Rule 3 R) (x : Field N) (p : L) := F.run (view p (input x))

theorem paint_shift (F : Rule 3 R) (x : Field N) (g p : L) :
    paint F (moveField g x) (p+g) = paint F x p := by
  unfold paint
  congr 1
  funext s q
  rw [view,view,← add_assoc,input_shift]

theorem paint_cycle (F : Rule 3 R) (x : Field N) : Cycle N (paint F x) := by
  intro p
  unfold paint
  congr 1
  funext s q
  rw [view,view,← add_assoc,input_diag]

omit [NeZero N] in
theorem paint_legal (F : Rule 3 R) {S : Label N → Prop} {x : Field N}
    (hs : (mix N).clique S) (hx : Charts.In S x) (hr : 2*F.guard ≤ N) :
    LegalColor R (paint F x) := by
  intro p i
  have k := F.legal _ ((proper_input hs hx hr).at_view p) i
  rw [view_add,add_comm (basis i)] at k
  exact k

def Gap (r : ℕ) (t : ZMod N) (x : ℤ) : Prop :=
  ∀ m : ℤ, m.natAbs ≤ r → ((x+m : ℤ) : ZMod N) ≠ t

def Safe (r : ℕ) (i : Index N) (p : L) : Prop :=
  Gap r i.1 (u₁ p) ∨ Gap r i.2 (u₂ p)

theorem gap_exists {r : ℕ} (hr : 2*r+1 < N) (s : ZMod N) : ∃ x : ℤ, Gap r s x := by
  refine ⟨s.val+(r : ℤ)+1,?_⟩
  intro m hm h
  have low : 0 < (r:ℤ)+1+m := by omega
  have high : (r:ℤ)+1+m < N := by omega
  have l : (((r:ℤ)+1+m : ℤ) : ZMod N) = 0 := by
    rw [show ((s.val:ℤ)+r+1+m) = s.val + ((r:ℤ)+1+m) by omega,Int.cast_add,
      Int.cast_natCast,ZMod.natCast_zmod_val] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have eq := ZMod.val_intCast (n := N) ((r:ℤ)+1+m)
  rw [l,ZMod.val_zero,Int.emod_eq_of_lt low.le high] at eq
  omega

theorem safe_two {r : ℕ} (hr : 2*r+1 < N) (i j : Index N) :
    ∃ p, Safe r i p ∧ Safe r j p := by
  obtain ⟨x,hx⟩ := gap_exists hr i.1
  obtain ⟨y,hy⟩ := gap_exists hr j.2
  exact ⟨point x y,.inl (by rwa [u₁_point]),.inr (by rwa [u₂_point])⟩

omit [NeZero N] in
theorem gap_add {r : ℕ} {t : ZMod N} {x : ℤ} (e : Gap r t x) (g : ℤ) :
    Gap r (t+(g:ZMod N)) (x+g) := by
  intro m hm h
  rw [add_right_comm x g,Int.cast_add] at h
  exact e m hm (add_right_cancel h)

omit [NeZero N] in
theorem Safe.shift {r : ℕ} {i : Index N} {p : L} (e : Safe r i p) (g : L) :
    Safe r (i+index N g) (p+g) := by
  unfold Safe
  rw [u₁_add,u₂_add]
  exact e.imp (fun h => gap_add h (u₁ g)) (fun h => gap_add h (u₂ g))

omit [NeZero N] in
theorem Safe.avoid {r : ℕ} {i : Index N} {p q : L} (e : Safe r i p)
    (h₁ : (u₁ q-u₁ p).natAbs ≤ r) (h₂ : (u₂ q-u₂ p).natAbs ≤ r) : index N q ≠ i := by
  rintro rfl
  rcases e with e|e
  · exact e _ h₁ (by rw [add_sub_cancel]; rfl)
  exact e _ h₂ (by rw [add_sub_cancel]; rfl)

omit [NeZero N] in
theorem remote (F : Rule 3 R) {x y : Field N} {i : Index N} {p q : L}
    (e : Apart i x y) (s : Safe (2*F.radius+4) i p)
    (h₁ : (u₁ q-u₁ p).natAbs ≤ 4) (h₂ : (u₂ q-u₂ p).natAbs ≤ 4) :
    paint F x q = paint F y q := by
  apply F.locality
  intro t a ha
  have z (j : Fin 3) : (a j).natAbs ≤ F.radius := by simpa using δ_le.mp ha j
  have g₀ := z 0
  have g₁ := z 1
  have g₂ := z 2
  have ne : index N (a+q) ≠ i := by
    apply s.avoid
    · rw [u₁_add]; unfold u₁ at *; omega
    rw [u₂_add]; unfold u₂ at *; omega
  simp only [view,input,e _ ne]

theorem safe_constant {K : Type} {f : L → K} {r : ℕ} {i : Index N} (hr : 2*r+1 < N)
    (diag_eq : ∀ p, f (p+diag) = f p)
    (x : ∀ p, Safe r i p → f (p+X) = f p) (y : ∀ p, Safe r i p → f (p+Y) = f p)
    {p q : L} (h : Safe r i p) (k : Safe r i q) : f p = f q := by
  obtain ⟨u,hu⟩ := gap_exists hr i.1
  obtain ⟨v,hv⟩ := gap_exists hr i.2
  have row {b : ℤ} (hb : Gap r i.2 b) (a c : ℤ) : f (point a b) = f (point c b) := by
    refine all_int (P := fun z => f (point z b) = f (point c b)) ?_ c rfl a
    intro z
    rw [point_right,x _ (.inr (by rwa [u₂_point]))]
  have col {a : ℤ} (ha : Gap r i.1 a) (b c : ℤ) : f (point a b) = f (point a c) := by
    refine all_int (P := fun z => f (point a z) = f (point a c)) ?_ c rfl b
    intro z
    rw [point_up,y _ (.inl (by rwa [u₁_point]))]
  have center (p : L) (hp : Safe r i p) : f p = f (point u v) := by
    rw [← along_diag diag_eq p]
    rcases hp with he|he
    · exact (col he _ v).trans (row hv _ u)
    exact (row he _ u).trans (col hu _ v)
  exact (center p h).trans (center q k).symm

omit [NeZero N] in
@[simp] theorem drift_u₁ (n : Fin N) : u₁ (drift n) = 0 := by simp [u₁,drift]

omit [NeZero N] in
@[simp] theorem drift_u₂ (n : Fin N) : u₂ (drift n) = 0 := by simp [u₂,drift]

theorem u₁_basis (j : Fin 3) : (u₁ (basis j)).natAbs ≤ 1 := by
  fin_cases j <;> simp [u₁,basis]
theorem u₂_basis (j : Fin 3) : (u₂ (basis j)).natAbs ≤ 1 := by
  fin_cases j <;> simp [u₂,basis]

theorem safe_state (F : Rule 3 R) (A : Routes R E D)
    {x y : Field N} {i : Index N} {p : L}
    (e : Apart i x y) (s : Safe (2*F.radius+4) i p) :
    state (N := N) A (paint F x) p = state A (paint F y) p := by
  apply phase_eq
  have h := phase_reads (N := N) (A.col ∘ paint F x) p 0 1
  have line (q : L) (h₁ : (u₁ q-u₁ p).natAbs ≤ 4) (h₂ : (u₂ q-u₂ p).natAbs ≤ 4)
      (l : Line (A.col ∘ paint F x) (state (N := N) A (paint F x) p) q) :
      Line (A.col ∘ paint F y) (state (N := N) A (paint F x) p) q := by
    intro n
    rw [l n]
    exact congrArg A.col (remote F e s (by simpa using h₁) (by simpa using h₂))
  exact ⟨line p (by simp) (by simp) h.first,
    line (p+X) (by simp) (by simp) h.second,line (p+X+Y) (by simp) (by simp) h.third⟩

omit [NeZero N] in
theorem safe_swap (F : Rule 3 R) (A : Routes R E D)
    {x y : Field N} {i : Index N} {p : L}
    (e : Apart i x y) (s : Safe (2*F.radius+4) i p) (q : L)
    (h₁ : (u₁ q-u₁ p).natAbs ≤ 2) (h₂ : (u₂ q-u₂ p).natAbs ≤ 2)
    (a b : Fin 3) :
    swap (N := N) A (paint F x) q a b = swap A (paint F y) q a b := by
  have h₃ := u₁_basis a
  have h₄ := u₁_basis b
  have h₅ := u₂_basis a
  have h₆ := u₂_basis b
  unfold swap
  congr 1
  funext n
  unfold cell
  congr 1 <;> apply remote F e s <;>
    simp only [u₁_add,u₂_add,drift_u₁,drift_u₂] <;> omega

omit [NeZero N] in
theorem safe_edges (F : Rule 3 R) (A : Routes R E D)
    {x y : Field N} {i : Index N} {p : L}
    (e : Apart i x y) (s : Safe (2*F.radius+4) i p) :
    east (N := N) A (paint F x) p = east A (paint F y) p ∧
    north (N := N) A (paint F x) p = north A (paint F y) p := by
  unfold east north
  rw [safe_swap F A e s (p+X+Y) (by simp) (by simp),safe_swap F A e s (p+X) (by simp) (by simp),
    safe_swap F A e s p (by simp) (by simp),safe_swap F A e s (p+X+Y) (by simp) (by simp)]
  exact ⟨rfl,rfl⟩

end

end Ribbon
end OrientedLatticeShift
