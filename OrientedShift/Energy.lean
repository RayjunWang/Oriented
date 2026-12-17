import OrientedShift.Transfer
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set OrientedLatticeShift.Grid OrientedLatticeShift.Coding
namespace OrientedLatticeShift
namespace Energy

variable {d k : ℕ}


/-- Break an interval into blocks of length a. Color the first block with
a separate color and alternate two colors through the other blocks. -/
def wave (p a x : ℤ) : Fin 16 :=
  if x % p < a then 2 else if (x % p / a) % 2 = 0 then 0 else 1

theorem wave_period (a p x : ℤ) : wave p a (x+p) = wave p a x := by
  simp [wave,Int.add_emod_right]

theorem wave_step {p a : ℤ} (ha : 0 < a) (hp : 2*a ≤ p) (x : ℤ) :
    wave p a x ≠ wave p a (x+a) := by
  have hp' : 0 < p := by omega
  have hx := Int.emod_nonneg x hp'.ne'
  have hx' := Int.emod_lt_of_pos x hp'
  have e : (x+a) % p = (x % p + a) % p := by
    rw [Int.add_emod x a p,Int.emod_eq_of_lt ha.le (show a < p by omega)]
  unfold wave
  rw [e]
  by_cases h : x % p + a < p
  · rw [Int.emod_eq_of_lt (by omega) h,
      Int.add_ediv_of_dvd_right (a := x % p) (dvd_refl a), Int.ediv_self ha.ne']
    split_ifs <;> omega
  · have he : (x % p + a) % p = x % p + a - p := by
      rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
    rw [he]
    split_ifs <;> omega

theorem wave_ne {p a : ℤ} (ha : a ≠ 0) (hp : 2*(a.natAbs : ℤ) ≤ p) (x : ℤ) :
    wave p a.natAbs x ≠ wave p a.natAbs (x+a) := by
  have h : (0 : ℤ) < a.natAbs := by omega
  by_cases he : 0 ≤ a
  · simpa [Int.natAbs_of_nonneg he] using wave_step h hp x
  · have eq : x+a+(a.natAbs : ℤ) = x := by omega
    have hx := wave_step h hp (x+a)
    rw [eq] at hx
    exact hx.symm

open Classical in
noncomputable def axis (j : Fin d) (s : Lattice d) : Fin d :=
  if s j ≠ 0 then j else if h : ∃ i, s i ≠ 0 then h.choose else j

theorem axis_nonzero (j : Fin d) {s : Lattice d} (hs : s ≠ 0) : s (axis j s) ≠ 0 := by
  have he : ∃ i, s i ≠ 0 := by
    by_contra! h
    exact hs (funext h)
  unfold axis
  split
  · assumption
  exact he.choose_spec

theorem axis_eq {s : Lattice d} {j : Fin d} (h : s j ≠ 0) : axis j s = j := by
  unfold axis
  rw [if_pos h]

/-- Period p on one side of a horizontal cut and p+1 on the other.
For a displacement transverse to the cut use only the transverse coordinate. -/
noncomputable def strip (p : ℕ) (j : Fin d) : Raw d := fun s x =>
  wave (if s j = 0 ∧ x j ≤ 0 then (p : ℤ) else ↑p+1)
    (s (axis j s)).natAbs (x (axis j s))

theorem strip_valid {p r : ℕ} (hp : 2*r ≤ p) (j : Fin d) : Proper r (strip p j) := by
  intro s hs hb x
  have he := δ_le.mp hb (axis j s)
  rw [Pi.zero_apply] at he
  unfold strip
  have same : (s j = 0 ∧ (x+s) j ≤ 0) = (s j = 0 ∧ x j ≤ 0) := by
    by_cases h : s j = 0 <;> simp [h]
  simp only [same]
  rw [Pi.add_apply]
  apply wave_ne (axis_nonzero j hs)
  split <;> omega

theorem strip_period {p : ℕ} {i j : Fin d} (hij : i ≠ j)
    (s x : Lattice d) (n : ℕ) (hn : n = if x j ≤ 0 then p else p+1) :
    strip p j s (x+n • basis i) = strip p j s x := by
  have ej : (x+n • basis i) j = x j := by simp [basis,hij.symm]
  unfold strip
  rw [ej]
  by_cases h : axis j s = i
  · have hs : s j = 0 := by
      by_contra e
      exact hij (h.symm.trans (axis_eq e))
    have hi : (x+n • basis i) i = x i + n := by simp [basis]
    rw [h,hi,hn]
    simp only [hs,true_and]
    split <;> simp [wave_period]
  · have hi : (x+n • basis i) (axis j s) = x (axis j s) := by simp [basis,h]
    rw [hi]

variable {R : Fin k → Fin k → Prop}

def Panel (R : Fin k → Fin k → Prop) (p q H : ℕ) (f : ℕ → ℕ → Fin k) : Prop :=
  (∀ x y, R (f x y) (f (x+1) y)) ∧ (∀ x y, R (f x y) (f x (y+1))) ∧
  (∀ x, f (x+p) 0 = f x 0) ∧ (∀ x, f (x+q) H = f x H) ∧
  (∀ x y, f (x+p*q) y = f x y)

theorem strip_multiple {i j : Fin d} (hij : i ≠ j) (x s : Lattice d)
    (p a b : ℕ) (ha : a = if x j ≤ 0 then p else p+1) :
    strip p j s (x+(a*b) • basis i) = strip p j s x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,add_smul,← add_assoc,strip_period hij s _ a ?_,ih]
    simpa [basis,hij.symm] using ha

theorem make_panel (L : Rule d R) {p : ℕ} (hp : 2*L.guard ≤ p)
    {i j : Fin d} (hij : i ≠ j) :
    ∃ H f, Panel R p (p+1) H f := by
  let h := L.radius
  let W := strip p j
  let o (x y : ℕ) : Lattice d := x • basis i + ((y : ℤ)-h) • basis j
  let f (x y : ℕ) := L.run (view (o x y) W)
  have hor (x y a : ℕ) : o (x+a) y = a • basis i + o x y := by
    unfold o
    rw [add_smul]
    abel
  have vert (x y : ℕ) : o x (y+1) = basis j + o x y := by
    unfold o
    rw [Nat.cast_add,Nat.cast_one,show (y : ℤ)+1-h = 1+(y-h) by omega,add_smul,one_smul]
    abel
  have pos (x y : ℕ) (g : Lattice d) :
      (g + o x y) j = g j + ((y : ℤ)-h) := by simp [o,basis,hij.symm]
  have same (x y a : ℕ)
      (he : ∀ s g, δ g 0 ≤ h → W s (g + o x y + a • basis i) = W s (g + o x y)) :
      f (x+a) y = f x y := by
    apply L.locality
    intro s g hg
    unfold view
    rw [hor,add_comm (a • basis i),← add_assoc]
    exact he _ _ hg
  refine ⟨2*h+1,f,?_,?_,?_,?_,?_⟩
  · intro x y
    unfold f
    rw [hor,one_smul]
    have he := L.legal (view (o x y) W) ((strip_valid hp j).at_view _) i
    rw [view_add] at he
    exact he
  · intro x y
    unfold f
    rw [vert]
    have he := L.legal (view (o x y) W) ((strip_valid hp j).at_view _) j
    rw [view_add] at he
    exact he
  · intro x
    apply same
    intro s g hg
    apply strip_period hij
    have he := δ_le.mp hg j
    rw [Pi.zero_apply] at he
    rw [pos, if_pos (by omega)]
  · intro x
    apply same
    intro s g hg
    apply strip_period hij
    have he := δ_le.mp hg j
    rw [Pi.zero_apply] at he
    rw [pos, if_neg (by omega)]
  · intro x y
    apply same
    intro s g _
    by_cases he : (g + o x y) j ≤ 0
    · exact strip_multiple hij _ _ _ _ _ (if_pos he).symm
    · rw [mul_comm]
      exact strip_multiple hij _ _ _ _ _ (if_neg he).symm

def Binary (R : Fin k → Fin k → Prop) (w : Fin k → Fin k → ℕ) : Prop :=
  (∀ a b, R a b → w a b ≤ 1) ∧
  ∀ a b c e, R a b → R a c → R b e → R c e → w a b + w b e = w a c + w c e

def total (w : Fin k → Fin k → ℕ) (g : ℕ → Fin k) (p : ℕ) : ℕ :=
  ∑ x ∈ Finset.range p, w (g x) (g (x+1))

theorem total_repeat (w : Fin k → Fin k → ℕ) {g : ℕ → Fin k} {p : ℕ}
    (hg : ∀ x, g (x+p) = g x) (n : ℕ) :
    total w g (n*p) = n * total w g p := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*p),Nat.succ_mul, ← ih]
    unfold total
    rw [Finset.sum_range_add,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm p i,hg,add_right_comm i p 1,hg]

theorem equal_totals {w : Fin k → Fin k → ℕ} (hw : Binary R w)
    {p q H : ℕ} {f : ℕ → ℕ → Fin k} (hf : Panel R p q H f) :
    q * total w (fun x => f x 0) p = p * total w (fun x => f x H) q := by
  obtain ⟨hor,vert,start,finish,cycle⟩ := hf
  let row (y n : ℕ) := total w (fun x => f x y) n
  have strip_sum (y n : ℕ) : row y n + w (f n y) (f n (y+1)) =
      w (f 0 y) (f 0 (y+1)) + row (y+1) n := by
    induction n with
    | zero => simp [row,total]
    | succ n ih =>
      have hs (l : ℕ) : row l (n+1) = row l n + w (f n l) (f (n+1) l) :=
        Finset.sum_range_succ _ _
      rw [hs,hs]
      have e := hw.2 _ _ _ _ (hor n y) (vert n y) (vert (n+1) y) (hor n (y+1))
      omega
  have hrow (y : ℕ) : row 0 (p*q) = row y (p*q) := by
    induction y with
    | zero => rfl
    | succ y ih =>
      have e := strip_sum y (p*q)
      have ec (a) : f (p*q) a = f 0 a := by simpa using cycle 0 a
      rw [ec,ec] at e
      omega
  rw [← total_repeat w (g := fun x => f x 0) start q,
      ← total_repeat w (g := fun x => f x H) finish p,mul_comm q]
  exact hrow H

theorem constant_weight {w : Fin k → Fin k → ℕ} (hw : Binary R w)
    {p H : ℕ} {f : ℕ → ℕ → Fin k} (hf : Panel R p (p+1) H f) :
    ∃ b : ℕ, b ≤ 1 ∧ ∀ i < p, w (f i 0) (f (i+1) 0) = b := by
  let g (i : ℕ) := w (f i 0) (f (i+1) 0)
  let v := ∑ i ∈ Finset.range p, g i
  have h (i : ℕ) (_ : i ∈ Finset.range p) : g i ≤ 1 := hw.1 _ _ (hf.1 i 0)
  have hd : p ∣ v := by
    have e : p ∣ (p+1)*v := ⟨_,equal_totals hw hf⟩
    rw [add_mul,one_mul] at e
    exact (Nat.dvd_add_iff_right (dvd_mul_right p v)).mpr e
  by_cases he : v = 0
  · exact ⟨0,by decide,fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
        (show ∑ i ∈ Finset.range p, g i = 0 from he) i (Finset.mem_range.mpr hi)⟩
  have hle : v ≤ p := by simpa [v] using Finset.sum_le_card_nsmul _ _ _ h
  have hsum : ∑ i ∈ Finset.range p, g i = ∑ _i ∈ Finset.range p, 1 := by
    simpa [v] using le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd)
  exact ⟨1,le_rfl,fun i hi => (Finset.sum_eq_sum_iff_of_le h).mp hsum i (Finset.mem_range.mpr hi)⟩

/-- A rank along edges of a given weight and a clock in each flat part of
the rank. The periods needed here divide six. -/
def Clock (R : Fin k → Fin k → Prop) (w : Fin k → Fin k → ℕ) (b : ℕ)
    (r z : Fin k → ℕ) (m : ℕ) : Prop :=
  (m = 2 ∨ m = 3) ∧
  ∀ x y, R x y → w x y = b →
    r x ≤ r y ∧ (r x = r y → z y = (z x + 1) % m)

theorem no_walk {w : Fin k → Fin k → ℕ} {b : ℕ} {r z : Fin k → ℕ} {m : ℕ}
    (hc : Clock R w b r z m) (t : ℕ) (g : ℕ → Fin k)
    (harc : ∀ i, R (g i) (g (i+1))) (hperiod : g (6*t+1) = g 0)
    (hmono : ∀ i < 6*t+1, w (g i) (g (i+1)) = b) : False := by
  have eq (i : ℕ) (hi : i ≤ 6*t+1) : r (g i) = r (g 0) := by
    have hle (a c : ℕ) (ha : a ≤ c) (hs : c ≤ 6*t+1) : r (g a) ≤ r (g c) := by
      induction c, ha using Nat.le_induction with
      | base => exact le_rfl
      | succ c _ ih =>
        exact (ih (by omega)).trans ((hc.2 _ _ (harc c) (hmono c hs)).1)
    have h := hle i _ hi le_rfl
    rw [hperiod] at h
    exact le_antisymm h (hle 0 _ (Nat.zero_le _) hi)
  have step (i : ℕ) (hi : i < 6*t+1) :
      z (g (i+1)) = (z (g i) + 1) % m :=
    (hc.2 _ _ (harc i) (hmono i hi)).2 ((eq _ (by omega)).trans (eq _ hi).symm)
  have e (i : ℕ) (hi : i < 6*t+1) : z (g (i+1)) = (z (g 0) + (i+1)) % m := by
    induction i with
    | zero => exact step 0 hi
    | succ i ih =>
      rw [step _ hi,ih (by omega),Nat.mod_add_mod,add_assoc]
  have h := e (6*t) (by omega)
  rw [hperiod] at h
  rcases hc.1 with h'|h' <;> rw [h'] at h <;> omega

theorem block {R : Fin k → Fin k → Prop} {w : Fin k → Fin k → ℕ}
    (hw : Binary R w)
    (clock : ∀ b : ℕ, b ≤ 1 → ∃ r z m, Clock R w b r z m)
    (hd : 1 < d) : ¬ContinuousTo d R := by
  intro h
  obtain ⟨L⟩ := transfer (by omega : 0 < d) h
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,hd⟩
  let p := 6 * L.guard + 1
  obtain ⟨H,f,hf⟩ := make_panel L (p := p) (by unfold p; omega)
    (show i ≠ j by simp [i,j])
  obtain ⟨b,hb,hm⟩ := constant_weight hw hf
  obtain ⟨r,z,m,hc⟩ := clock b hb
  exact no_walk hc L.guard (fun i => f i 0) (fun i => hf.1 i 0)
    (by simpa [p] using hf.2.2.1 0) hm

end Energy
end OrientedLatticeShift
