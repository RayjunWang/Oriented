import OrientedShift.Routes

/-! A small set of relations is enough to verify the cube condition.
A chord splits a hexagon into two squares together with triangle moves
at a fixed site. No distinctness assumption on colors is needed. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Faces

open Trace Sites Tokens
noncomputable section

section Identities

variable {H : Type} [Group H]

theorem swap_triangle {x y z : H} (h : x*y = z) : z*y⁻¹ = x := by
  rw [← h,mul_inv_cancel_right]

theorem swap_triangle' {x y z : H} (h : x*y = z) : x⁻¹*z = y := by
  rw [← h,inv_mul_cancel_left]

theorem swap_square {x y z t : H} (h : x*y = z*t) : x⁻¹*z = y*t⁻¹ := by
  have e := congrArg (fun p => x⁻¹*p*t⁻¹) h
  simpa [mul_assoc] using e.symm

theorem swap_square' {x y z t : H} (h : x*y = z*t) : t*y⁻¹ = z⁻¹*x := by
  exact (swap_square h.symm).symm

def Hex (x y z r s t : H) := x*y*z*r*s*t = 1

theorem Hex.shift {x y z r s t : H} (h : Hex z r s t x y) : Hex x y z r s t := by
  unfold Hex at *
  rw [mul_assoc _ x y] at h
  simpa only [mul_assoc] using mul_eq_one_comm.mp h

theorem Hex.chord {x y z r s t u v w m : H}
    (a : x*y = u*v) (b : v*z = w) (c : w*r = m*s⁻¹)
    (d : u*m = t⁻¹) : Hex x y z r s t := by
  unfold Hex
  rw [a,mul_assoc u v,b,mul_assoc u w,c,← mul_assoc u m,d]
  simp [mul_assoc]

end Identities

variable {C V : Type} {E : Network V} {R : C → C → Prop}

abbrev Paths (C : Type) {V : Type} (E : Network V) := C → C → C → C → List (Edge E)

def Line3 (R : C → C → Prop) (a b c d t : C) :=
  R a b ∧ R a c ∧ R a d ∧ R b t ∧ R c t ∧ R d t

def Rect (R : C → C → Prop) (a b c e f h : C) :=
  R a b ∧ R a c ∧ R b e ∧ R c e ∧ R b f ∧ R c f ∧ R e h ∧ R f h

def Sq (P : Paths C E) (a b c e f h : C) : Prop :=
  spell (0:J) (P a b c e) * spell 1 (P c e f h) =
    spell 1 (P b e f h) * spell 0 (P a b c f)

def Cell (P : Paths C E) (a b c d e f g h : C) :=
  Cube (P a b c e) (P c e g h) (P a c d g) (P d g f h) (P a d b f) (P b f e h)

structure Laws (R : C → C → Prop) (P : Paths C E) : Prop where
  rev : ∀ {a b c d}, Diamond R a b c d → P a c b d = back (P a b c d)
  tri : ∀ {a b c d t}, Line3 R a b c d t → ∀ s : J,
    spell s (P a b c t) * spell s (P a c d t) = spell s (P a b d t)
  square : ∀ {a b c e f h}, Rect R a b c e f h → Sq P a b c e f h
  hollow : ∀ {a b c d e f g h}, Box R a b c d e f g h → ¬R b g → ¬R c f → ¬R d e →
    Cell P a b c d e f g h

variable {P : Paths C E} {a b c d e f g h : C}

theorem Laws.with_chord (l : Laws R P) (w : Box R a b c d e f g h) (ch : R b g) :
    Cell P a b c d e f g h := by
  obtain ⟨ab,ac,ad,be,ce,bf,df,cg,dg,eh,fh,gh⟩ := w
  have s₁ := l.square (a := a) (b := b) (c := c) (e := e) (f := g) (h := h)
    ⟨ab,ac,be,ce,ch,cg,eh,gh⟩
  have s₂ := l.square (a := a) (b := b) (c := d) (e := g) (f := f) (h := h)
    ⟨ab,ad,ch,dg,bf,df,gh,fh⟩
  have t₁ := l.tri (a := a) (b := b) (c := c) (d := d) (t := g) ⟨ab,ac,ad,ch,cg,dg⟩ 0
  have t₂ := l.tri (a := b) (b := e) (c := g) (d := f) (t := h) ⟨be,ch,bf,eh,gh,fh⟩ 1
  have r₁ : P a b d f = back (P a d b f) := l.rev ⟨ad,df,ab,bf⟩
  have r₂ : P b e f h = back (P b f e h) := l.rev ⟨bf,fh,be,eh⟩
  unfold Sq at s₁ s₂
  rw [r₁,spell_back] at s₂
  rw [r₂,spell_back] at t₂
  exact Hex.chord s₁ t₁ s₂ t₂

theorem Laws.all (l : Laws R P) (w : Box R a b c d e f g h) :
    Cell P a b c d e f g h := by
  by_cases a₁ : R b g
  · exact l.with_chord w a₁
  obtain ⟨ab,ac,ad,be,ce,bf,df,cg,dg,eh,fh,gh⟩ := w
  by_cases a₂ : R c f
  · have u : Box R a c d b g e f h := ⟨ac,ad,ab,cg,dg,ce,be,df,bf,gh,eh,fh⟩
    exact Hex.shift (l.with_chord u a₂)
  by_cases a₃ : R d e
  · have u : Box R a d b c f g e h := ⟨ad,ab,ac,df,bf,dg,cg,be,ce,fh,gh,eh⟩
    exact Hex.shift (Hex.shift (l.with_chord u a₃))
  exact l.hollow ⟨ab,ac,ad,be,ce,bf,df,cg,dg,eh,fh,gh⟩ a₁ a₂ a₃

def Tri (P : Paths C E) (a b c d t : C) := ∀ s : J,
  spell s (P a b c t) * spell s (P a c d t) = spell s (P a b d t)

structure Ordered {k : ℕ} (R : Fin k → Fin k → Prop) (P : Paths (Fin k) E) : Prop where
  refl : ∀ a b t, P a b b t = []
  rev : ∀ a b c t, P a c b t = back (P a b c t)
  tri : ∀ {a b c d t}, Line3 R a b c d t → b < c → c < d → Tri P a b c d t
  square : ∀ {a b c e f h}, Rect R a b c e f h → b < c → e < f → Sq P a b c e f h
  hollow : ∀ {a b c d e f g h}, Box R a b c d e f g h → ¬R b g → ¬R c f → ¬R d e →
    Cell P a b c d e f g h

namespace Ordered
variable {k : ℕ} {R : Fin k → Fin k → Prop} {P : Paths (Fin k) E}
  {a b c d e f g h t : Fin k} (o : Ordered R P)

include o

theorem inv (a b c t : Fin k) (s : J) :
    spell s (P a c b t) = (spell s (P a b c t))⁻¹ := by rw [o.rev a b c,spell_back]

theorem first (l : Tri P a b c d t) : Tri P a c b d t := by
  intro s
  rw [o.inv a b c t]
  exact swap_triangle' (l s)

theorem last (l : Tri P a b c d t) : Tri P a b d c t := by
  intro s
  rw [o.inv a c d t]
  exact swap_triangle (l s)

theorem close_tri (h : Line3 R a b c d t) : Tri P a b c d t := by
  obtain ⟨ab,ac,ad,bt,ct,dt⟩ := h
  rcases lt_trichotomy b c with bc|rfl|cb
  · rcases lt_trichotomy c d with cd|rfl|dc
    · exact o.tri ⟨ab,ac,ad,bt,ct,dt⟩ bc cd
    · intro s; rw [o.refl,spell_nil,mul_one]
    rcases lt_trichotomy b d with bd|rfl|db
    · exact o.last (o.tri ⟨ab,ad,ac,bt,dt,ct⟩ bd dc)
    · intro s; rw [o.inv a b c,o.refl,spell_nil,mul_inv_cancel]
    exact o.last (o.first (o.tri ⟨ad,ab,ac,dt,bt,ct⟩ db bc))
  · intro s; rw [o.refl,spell_nil,one_mul]
  apply o.first
  rcases lt_trichotomy b d with bd|rfl|db
  · exact o.tri ⟨ac,ab,ad,ct,bt,dt⟩ cb bd
  · intro s; rw [o.refl,spell_nil,mul_one]
  rcases lt_trichotomy c d with cd|rfl|dc
  · exact o.last (o.tri ⟨ac,ad,ab,ct,dt,bt⟩ cd db)
  · intro s; rw [o.inv a c b,o.refl,spell_nil,mul_inv_cancel]
  exact o.last (o.first (o.tri ⟨ad,ac,ab,dt,ct,bt⟩ dc cb))

theorem flip_first (l : Sq P a b c e f h) : Sq P a c b e f h := by
  unfold Sq at *
  rw [o.inv a b c e,o.inv a b c f]
  exact swap_square l

theorem flip_last (l : Sq P a b c e f h) : Sq P a b c f e h := by
  unfold Sq at *
  rw [o.inv b e f h,o.inv c e f h]
  exact swap_square' l

theorem close_sq (l : Rect R a b c e f h) : Sq P a b c e f h := by
  obtain ⟨ab,ac,be,ce,bf,cf,eh,fh⟩ := l
  rcases lt_trichotomy b c with bc|rfl|cb
  · rcases lt_trichotomy e f with ef|rfl|fe
    · exact o.square ⟨ab,ac,be,ce,bf,cf,eh,fh⟩ bc ef
    · simp [Sq,o.refl]
    exact o.flip_last (o.square ⟨ab,ac,bf,cf,be,ce,fh,eh⟩ bc fe)
  · simp [Sq,o.refl]
  apply o.flip_first
  rcases lt_trichotomy e f with ef|rfl|fe
  · exact o.square ⟨ac,ab,ce,be,cf,bf,eh,fh⟩ cb ef
  · simp [Sq,o.refl]
  exact o.flip_last (o.square ⟨ac,ab,cf,bf,ce,be,fh,eh⟩ cb fe)

theorem laws : Laws R P where
  rev _ := o.rev _ _ _ _
  tri h := o.close_tri h
  square h := o.close_sq h
  hollow := o.hollow

end Ordered

end

end Faces
end OrientedLatticeShift
