import OrientedShift.Verify

/-! Check the two-path equations only at actual arcs. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Certificate
open Check

def balance (A W : ℕ) : Bool :=
  let r := arcBit 7 A
  let w := fun x y => bit W (7*x+y)
  each fun a => each fun b => guard (r a b) <|
    w a b ≤ 1 &&
      each fun c => guard (r a c) <|
      each fun e => guard (r b e && r c e) <|
        w a b + w b e == w a c + w c e

theorem balanced {A W : ℕ} (h : balance A W) :
    Energy.Binary (arc 7 A) (weight W) := by
  dsimp only [balance] at h
  have step (a b : Fin 7) (e : arc 7 A a b) :=
    split_ok (guarded (each_ok (each_ok h a) b) (yes a b e))
  constructor
  · exact fun a b e => of_decide_eq_true (step a b e).1
  intro a b c d ab ac bd cd
  have k := guarded (each_ok (step a b ab).2 c) (yes a c ac)
  have l := guarded (each_ok k d) (both (yes _ _ bd) (yes _ _ cd))
  exact beq_iff_eq.mp l

def testTime (A W i r z m : ℕ) : Bool :=
  let read := fun p x => (p >>> (4*x)) &&& 15
  (m == 2 || m == 3) && each fun a => each fun b =>
    guard (arcBit 7 A a b && bit W (7*a+b) == i) <|
      read r a ≤ read r b && (read r a != read r b || read z b == (read z a + 1) % m)

theorem clock_valid {A W i r z m : ℕ} (h : testTime A W i r z m) :
    Energy.Clock (arc 7 A) (weight W) i (entry r) (entry z) m := by
  dsimp only [testTime] at h
  obtain ⟨e,h⟩ := split_ok h
  refine ⟨by simpa using e,?_⟩
  intro a b ab w
  have k := guarded (each_ok (each_ok h a) b) (both (yes _ _ ab) (beq_iff_eq.mpr w))
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at k
  exact ⟨k.1,fun eq => k.2.resolve_left (not_not.mpr eq)⟩

theorem fastEnergy {A : ℕ} (W r z m s u n : ℕ)
    (h : balance A W && testTime A W 0 r z m && testTime A W 1 s u n) :
    No 3 7 A := by
  obtain ⟨h,t⟩ := split_ok h
  obtain ⟨b,q⟩ := split_ok h
  exact fromEnergy (by decide) W r z m s u n ⟨balanced b,clock_valid q,clock_valid t⟩

end Certificate
end OrientedLatticeShift
