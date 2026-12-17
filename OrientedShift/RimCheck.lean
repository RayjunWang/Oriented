import OrientedShift.CornersCheck

/-! Checking the six corners and carrying an equality across a hexagon. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Nine
open Leg


open Dial

abbrev Index := Fin 3 × Fin 3

def swap (r : Bool) (i j : Fin 3) : Index := if r then (j,i) else (i,j)

def Neighbor (x y : Index) :=
  x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ (x.1 = y.1 ∨ x.2 = y.2)

theorem around : ∀ r : Bool,
    Neighbor (swap r 0 1) (swap r 0 2) ∧
    Neighbor (swap r 0 2) (swap r 1 2) ∧
    Neighbor (swap r 1 2) (swap r 1 0) ∧
    Neighbor (swap r 1 0) (swap r 2 0) ∧
    Neighbor (swap r 2 0) (swap r 2 1) ∧
    Neighbor (swap r 0 1) (swap r 2 1) := by unfold Neighbor; decide

def test3 (f : Fin 3 → Bool) := f 0 && f 1 && f 2

theorem all3 {f : Fin 3 → Bool} (h : test3 f) (i : Fin 3) : f i := by
  simp only [test3,Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  exact h.2

def table (a n : ℕ) (k : Fin 9) (r : Fin 9) (i : Fin 3) : Fin 8 :=
  if r = k then ⟨digit n i.val,Nat.mod_lt _ (by decide)⟩
  else if r = k+1 then ⟨digit n (i.val+3),Nat.mod_lt _ (by decide)⟩ else readWord a r

def allow (k : Fin 9) (f : Fin 9 → Fin 3 → Fin 8) :=
  all9 fun u => test3 fun i => test3 fun j =>
    (u == k && i == j) || bit8 (f u i) (f (u+1) j)

theorem allow_sound {k : Fin 9} {f : Fin 9 → Fin 3 → Fin 8} (h : allow k f) : Admits k f := by
  intro u i j r
  have l := all3 (all3 (every h u) i) j
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at l
  exact yes8 _ _ (l.resolve_left (fun e => r.elim (fun a => a e.1) (fun a => a e.2)))

def matchWord (k : Fin 9) (f : Fin 9 → Fin 3 → Fin 8) (p : Index) (a : ℕ) :=
  all9 (fun r => f r (if r = k then p.1 else p.2) == readWord a r)

def hexTest (a b c e f g n : ℕ) (k : Fin 9) (r : Bool) :=
  let t := table a n k
  pair a g &&
  (allow k t &&
  (matchWord k t (swap r 0 1) a &&
  (matchWord k t (swap r 0 2) b &&
  (matchWord k t (swap r 1 2) c &&
  (matchWord k t (swap r 1 0) e &&
  (matchWord k t (swap r 2 0) f && matchWord k t (swap r 2 1) g))))))

variable {a b c e f g d : ℕ} {D : Dial d} {u : Track D a} {v : Track D b}
    {w : Track D c} {x : Track D e} {y : Track D f} {z : Track D g}

def Draws (P : Panel) (p : Index) (a : ℕ) := P.word p.1 p.2 = readWord a

theorem draws {k : Fin 9} {f : Fin 9 → Fin 3 → Fin 8} {p : Index}
    (h : allow k f) (e : matchWord k f p a) : Draws ⟨k,f,allow_sound h⟩ p a :=
  funext fun i => eq_of_beq (every e i)

def spoke (P : Panel) (D : Dial d) (p : Index) := P.arm D p.1 p.2

variable {P : Panel} {p q : Index}

theorem turn_spoke (D : Dial d) (m : Draws P p a) (n : Draws P q b) (s : Neighbor p q) :
    spoke P D p * D.edge (readWord a) (readWord b) = spoke P D q := by
  unfold Draws at m n
  rw [← m,← n]
  exact P.swing D s.1 s.2.1 s.2.2

theorem end_spoke (D : Dial d) (m : Draws P p a) (e : p.1 ≠ p.2) :
    (spoke P D p).dst = D.vertex (readWord a) := by
  unfold Draws at m
  rw [← m]
  exact P.arm_dst D e

def Carries (P : Panel) (l : Leg D.Space) (p : Index) (u : Track D a) :=
  l.dst = P.disk D 0 ∧ l * spoke P D p = u.leg

theorem begin_at (u : Track D a) (m : Draws P p a) (e : p.1 ≠ p.2) :
    ∃ l, Carries P l p u := by
  have h : u.leg.dst = ((spoke P D p)⁻¹).src := u.dst.trans (end_spoke D m e).symm
  refine ⟨u.leg * (spoke P D p)⁻¹,dst_mul h,?_⟩
  rw [assoc h (dst_inv _),inv_mul,stop_right (show u.leg.dst = (spoke P D p).dst from h)]

theorem advance {l : Leg D.Space} (r : Carries P l p u)
    (m : Draws P p a) (n : Draws P q b) (s : Neighbor p q) (f : Fits (readWord a) (readWord b)) :
    u.leg * D.edge (readWord a) (readWord b) = l * spoke P D q := by
  have h : l.dst = (spoke P D p).src := r.1
  rw [← r.2,assoc h ((end_spoke D m s.1).trans (D.edge_src f).symm),turn_spoke D m n s]

theorem Carries.step {l : Leg D.Space} (r : Carries P l p u)
    (m : Draws P p a) (n : Draws P q b) (s : Neighbor p q) (t : Fact u v) :
    Carries P l q v :=
  ⟨r.1,(advance r m n s t.fits).symm.trans t.path⟩

theorem Fact.hex (h₁ : Fact u v) (h₂ : Fact v w) (h₃ : Fact w x)
    (h₄ : Fact x y) (h₅ : Fact y z) (n : ℕ) (k : Fin 9) (r : Bool)
    (t : hexTest a b c e f g n k r) : Fact u z := by
  simp only [hexTest,Bool.and_eq_true] at t
  obtain ⟨ab,H,A,B,C,E,F,G⟩ := t
  have ma := draws H A
  have mb := draws H B
  have mc := draws H C
  have me := draws H E
  have mf := draws H F
  have mg := draws H G
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆⟩ := around r
  obtain ⟨l,ra⟩ := begin_at u ma r₁.1
  have rb := ra.step ma mb r₁ h₁
  have rc := rb.step mb mc r₂ h₂
  have re := rc.step mc me r₃ h₃
  have rf := re.step me mf r₄ h₄
  have rg := rf.step mf mg r₅ h₅
  have ok := getPair u.valid z.valid ab
  exact ⟨ok,(advance ra ma mg r₆ ok).trans rg.2⟩

end Nine

end
end Circuit
end OrientedLatticeShift
