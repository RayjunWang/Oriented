import OrientedShift.Rim

/-! Checking finite word data by kernel reduction. A code stores nine colors
in successive blocks of three bits, starting with the least significant block. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Nine
open Leg


open Dial

def digit (x i : ℕ) : ℕ := (x >>> (3*i)) % 8
def readWord (x : ℕ) : Word := fun i => ⟨digit x i.val,Nat.mod_lt _ (by decide)⟩

def all9 (f : Fin 9 → Bool) :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8

theorem every {f : Fin 9 → Bool} (h : all9 f) (i : Fin 9) : f i := by
  simp only [all9,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := h
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇
  exact h₈

def bit8 (x y : Fin 8) : Bool :=
  (8158859030891170890 >>> (8*x.val + y.val)) % 2 == 1

theorem yes8 : ∀ x y, bit8 x y → T8 x y := by unfold bit8 T8; decide

def packedCross (a b : ℕ) := all9 fun k => bit8 (readWord a k) (readWord b (k+1))
def pair (a b : ℕ) := packedCross a b && packedCross b a
def next (a b : ℕ) := packedCross b b && pair a b

variable {a b c e f g d : ℕ} {D : Dial d}

theorem two {p q : Bool} (h : p && q) : p = true ∧ q = true := by
  simpa only [Bool.and_eq_true] using h

theorem getCross (h : packedCross a b) : Cross (readWord a) (readWord b) :=
  fun k => yes8 _ _ (every h k)

theorem getPair (ha : Valid (readWord a)) (hb : Valid (readWord b)) (h : pair a b) :
    Fits (readWord a) (readWord b) :=
  ⟨ha,hb,getCross (two h).1,getCross (two h).2⟩

structure Track (D : Dial d) (a : ℕ) where
  leg : Leg D.Space
  valid : Valid (readWord a)
  dst : leg.dst = D.vertex (readWord a)

structure Fact (u : Track D a) (v : Track D b) : Prop where
  fits : Fits (readWord a) (readWord b)
  path : u.leg * D.edge (readWord a) (readWord b) = v.leg

variable {u : Track D a} {v : Track D b} {w : Track D c} {x : Track D e}

def root (D : Dial d) (a : ℕ) (h : packedCross a a) : Track D a :=
  ⟨stop _,getCross h,rfl⟩

def attach (u : Track D a) (b : ℕ) (h : next a b) : {v : Track D b // Fact u v} := by
  have k := two h
  have p := getPair u.valid (getCross k.1) k.2
  have e := u.dst.trans (D.edge_src p).symm
  exact ⟨⟨u.leg * D.edge _ _,p.right,(dst_mul e).trans (D.edge_dst p)⟩,p,rfl⟩

theorem Fact.meets (p : Fact u v) :
    u.leg.dst = (D.edge (readWord a) (readWord b)).src :=
  u.dst.trans (D.edge_src p.fits).symm

theorem Fact.rev (p : Fact u v) : Fact v u := by
  refine ⟨p.fits.swap,?_⟩
  rw [D.edge_rev p.fits,← p.path,cancel_right p.meets]

theorem Fact.tri (p : Fact u v) (q : Fact v w) (h : pair a c) : Fact u w := by
  have r := getPair u.valid w.valid h
  refine ⟨r,?_⟩
  rw [← D.triangle p.fits q.fits r,
    ← assoc p.meets ((D.edge_dst p.fits).trans (D.edge_src q.fits).symm),p.path,q.path]

theorem Fact.quad (p : Fact u v) (q : Fact v w) (r : Fact w x)
    (h : pair a c && pair a e) : Fact u x :=
  (p.tri q (two h).1).tri r (two h).2

end Nine

end
end Circuit
end OrientedLatticeShift
