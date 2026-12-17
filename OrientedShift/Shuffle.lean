import OrientedShift.Height

/-! Bit matrix operations for the seven-color case tree. A relocation
copies seven masked pieces into a common matrix. A bit of any one piece
survives in the result, even if destination positions overlap. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Certificate
open Check

def join7 (f : ℕ → ℕ) : ℕ :=
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5 ||| f 6

theorem join7_ok {f : ℕ → ℕ} {j : ℕ} (i : Fin 7) (e : (f i).testBit j) :
    (join7 f).testBit j := by
  simp only [join7,Nat.testBit_or,Bool.or_eq_true]
  fin_cases i <;> simp_all

def relocate (A mask : ℕ) (s t : ℕ → ℕ) :=
  join7 fun i => ((A >>> s i) &&& mask) <<< t i

theorem move_bit {A mask z : ℕ} {s t : ℕ → ℕ} (i : Fin 7)
    (h : A.testBit (s i+z)) (m : mask.testBit z) :
    (relocate A mask s t).testBit (t i+z) := by
  unfold relocate
  apply join7_ok i
  simp only [Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight]
  simp [h,m]

def transpose7 (A : ℕ) :=
  (relocate A 282578800148737 id (7*·) ||| relocate A 282578800148737 (7*·) id) &&& 562949953421311

theorem swap_bit {A : ℕ} (a b : Fin 7) (h : A.testBit (7*a+b)) :
    (transpose7 A).testBit (7*b+a) := by
  have m (i : Fin 7) : (282578800148737 : ℕ).testBit (8*i) := by fin_cases i <;> decide
  have small : (562949953421311 : ℕ).testBit (7*b+a) = true := by
    have hmask : ∀ i : Fin 49, (562949953421311 : ℕ).testBit i = true := by decide
    exact hmask ⟨7*b.val+a.val,by omega⟩
  rw [transpose7,Nat.testBit_and,small,Bool.and_true,Nat.testBit_or,Bool.or_eq_true]
  rcases le_total a.val b.val with l|l
  · left
    let i : Fin 7 := ⟨b.val-a.val,by omega⟩
    have s : id i.val + 8*a.val = 7*a.val+b.val := by simp [i]; omega
    have t : 7*i.val + 8*a.val = 7*b.val+a.val := by simp [i]; omega
    rw [← t]
    exact move_bit (s := id) (t := (7*·)) i (s.symm ▸ h) (m a)
  right
  let i : Fin 7 := ⟨a.val-b.val,by omega⟩
  have s : 7*i.val + 8*b.val = 7*a.val+b.val := by simp [i]; omega
  have t : id i.val + 8*b.val = 7*b.val+a.val := by simp [i]; omega
  rw [← t]
  exact move_bit (s := (7*·)) (t := id) i (s.symm ▸ h) (m b)

def image7 (p x : ℕ) := ((p >>> (4*x)) &&& 15) % 7

def permute (p A : ℕ) : ℕ :=
  let u := relocate A 127 (7*·) (fun i => 7*image7 p i)
  relocate u 4432676798593 id (image7 p)

theorem permute_bit {A : ℕ} (p : ℕ) (a b : Fin 7) (h : A.testBit (7*a+b)) :
    (permute p A).testBit (7*image7 p a+image7 p b) := by
  have m (i : Fin 7) : (127 : ℕ).testBit i := by fin_cases i <;> decide
  have n (i : Fin 7) : (4432676798593 : ℕ).testBit (7*i) := by fin_cases i <;> decide
  have k := move_bit (s := (7*·)) (t := fun i => 7*image7 p i) a h (m b)
  rw [Nat.add_comm] at k ⊢
  exact move_bit (s := id) (t := image7 p) b k (n (numbering 7 p a))

def turnTarget (p : ℕ) := bit p 28 == 1

def label (p : ℕ) (a : Fin 7) := if p = 0 then a else numbering 7 p a

def arranged (p A : ℕ) := if p = 0 then A else permute p A

def shifted (p A : ℕ) :=
  if turnTarget p then transpose7 (arranged p A) else arranged p A

def testPart (A x y B p : ℕ) : Bool :=
  x < 7 && y < 7 && ((p == 0 || each (fun i => image7 (p >>> 29) (image7 p i) == i)) &&
    shifted p (A ^^^ (1 <<< (7*x+y))) == B)

variable {A B C x y p : ℕ}

theorem inject_label (ht : testPart A x y B p) : Function.Injective (label p) := by
  have h := (split_ok (split_ok ht).2).1
  rw [Bool.or_eq_true,beq_iff_eq] at h
  by_cases e : p = 0
  · simp only [e]
    exact fun _ _ eq => eq
  have l (a : Fin 7) := beq_iff_eq.mp (each_ok (h.resolve_left e) a)
  intro a b hab
  simp only [label,if_neg e] at hab
  have k : image7 p a = image7 p b := congrArg Fin.val hab
  exact Fin.ext ((l a).symm.trans ((congrArg (image7 (p >>> 29)) k).trans (l b)))

theorem arc_iff (a b : Fin 7) : arc 7 A a b ↔ A.testBit (7*a+b) = true := by
  simp only [arc,bit,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

theorem arranged_bit (p : ℕ) (a b : Fin 7) (h : A.testBit (7*a+b)) :
    (arranged p A).testBit (7*(label p a).val+(label p b).val) := by
  by_cases e : p = 0
  · simpa [arranged,label,e] using h
  simp only [arranged,label,if_neg e]
  exact permute_bit p a b h

theorem test_sound (ht : testPart A x y B p)
    (a b : Fin 7) (h : arc 7 A a b) (e : ¬(a.val = x ∧ b.val = y))
    :
    if turnTarget p then arc 7 B (label p b) (label p a)
    else arc 7 B (label p a) (label p b) := by
  obtain ⟨bounds,ht⟩ := split_ok ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at bounds
  have h' := (arc_iff _ _).mp h
  have q : 7*x+y ≠ 7*a.val+b.val := by omega
  have k : (A ^^^ (1 <<< (7*x+y))).testBit (7*a+b) := by
    rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false q,Bool.xor_false]
    exact h'
  have l := arranged_bit p a b k
  rw [← beq_iff_eq.mp (split_ok ht).2,shifted]
  split
  · exact (arc_iff _ _).mpr (swap_bit _ _ l)
  exact (arc_iff _ _).mpr l

end Certificate
end OrientedLatticeShift
