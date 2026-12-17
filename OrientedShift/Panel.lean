import OrientedShift.Strand
import OrientedShift.Words

/-! A panel allows three lower and three upper choices, with only unequal
indices required across the specified gap. Its filling is parametrized by
three real numbers. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg


open Grid Set Relation Filter
open scoped Topology

def Admits (cut : Fin 9) (f : Fin 9 → Fin 3 → Fin 8) :=
  ∀ k i j, (k ≠ cut ∨ i ≠ j) → T8 (f k i) (f (k+1) j)

structure Panel where
  cut : Fin 9
  f : Fin 9 → Fin 3 → Fin 8
  ok : Admits cut f

namespace Panel

variable {d : ℕ} (P : Panel) (D : Dial d)

def word (i j : Fin 3) : Word := fun k => P.f k (if k = P.cut then i else j)

theorem next : P.cut + 1 ≠ P.cut := by
  have : ∀ k : Fin 9, k + 1 ≠ k := by decide
  exact this _

theorem valid {i j : Fin 3} (h : i ≠ j) : Valid (P.word i j) := by
  intro k
  apply P.ok
  by_cases e : k = P.cut
  · subst k
    right
    simpa [P.next] using h
  exact Or.inl e

def opts (z : Scores) (t : ℤ) : Set (Fin 8) :=
  {b | ∃ a, b = P.f (pos9 t) a ∧
    (if pos9 t = P.cut then Low (D.score t z) a else High (D.score t z) a)}

def pick (z : Scores) (t : ℤ) : Fin 8 :=
  P.f (pos9 t) (if pos9 t = P.cut then low (D.score t z) else high (D.score t z))

theorem legal (z : Scores) : Follows D.χ (P.opts D z) (P.pick D z) := by
  constructor
  · intro t
    refine ⟨_,rfl,?_⟩
    split
    · exact picked_low _
    exact picked_high _
  intro t i
  unfold pick
  rw [D.pos9_step]
  apply P.ok
  by_cases e : pos9 t = P.cut
  · right
    rw [e,if_pos rfl,if_neg P.next]
    exact D.distinct i t z
  exact Or.inl e

theorem danger {z : Scores} {t : ℤ} {u v : Lattice d}
    (h : Trouble D.χ (P.opts D z) t u v) : D.Link t z u v := by
  obtain ⟨⟨i,rfl⟩,a,⟨r,rfl,hr⟩,b,⟨s,rfl,hs⟩,hn⟩ := h
  rw [map_add,← add_assoc,D.pos9_step] at hn hs
  have e : pos9 (t+D.χ u) = P.cut := by
    by_contra k
    exact hn (P.ok _ _ _ (Or.inl k))
  have f : r = s := by
    by_contra k
    exact hn (P.ok _ _ _ (Or.inr k))
  subst s
  rw [if_pos e] at hr
  rw [e,if_neg P.next] at hs
  obtain ⟨_,l,k⟩ := D.ties i (t+D.χ u) z hr hs
  refine ⟨_,D.key_step t u i,l,?_⟩
  rw [value,map_add,← add_assoc]
  exact k

def fill (z : Scores) : D.Space where
  opts := P.opts D z
  per t := by
    have e : D.score (t+D.M) z = D.score t z := by
      funext a; rw [score,score,count_per]
    unfold opts
    rw [D.pos9_period,e]
  possible := ⟨_,P.legal D z⟩
  safe := by
    intro t u v e
    apply diameter (D := D) (z := z) (t := t)
    exact ReflTransGen.mono (fun _ _ h =>
      h.elim (P.danger D) (fun k => (P.danger D k).symm)) _ _ e

theorem close_scores (D : Dial d) (z : Scores) (t : ℤ) : ∀ᶠ y in 𝓝 z,
    ∀ a b, D.score t y a ≤ D.score t y b → D.score t z a ≤ D.score t z b := by
  have o (a) : Continuous fun y => D.score t y a :=
    (continuous_apply a).sub continuous_const
  refine eventually_all.mpr (fun a => eventually_all.mpr (fun b => ?_))
  by_cases h : D.score t z a ≤ D.score t z b
  · exact Eventually.of_forall (fun _ _ => h)
  filter_upwards [(isOpen_lt (o b) (o a)).mem_nhds (lt_of_not_ge h)] with y hy
  exact fun e => (not_le_of_gt hy e).elim

theorem close_opts (z : Scores) (t : ℤ) : ∀ᶠ y in 𝓝 z,
    (P.fill D y).opts t ⊆ (P.fill D z).opts t := by
  filter_upwards [close_scores D z t] with y h
  rintro a ⟨b,e,k⟩
  refine ⟨b,e,?_⟩
  split_ifs at k ⊢
  · exact fun i => h _ _ (k i)
  exact fun i => h _ _ (k i)

theorem continuous : Continuous (P.fill D) := by
  apply Room.cont
  intro z
  have r : ∀ᶠ y in 𝓝 z, ∀ i : Fin D.M,
      (P.fill D y).opts (0 + i.val) ⊆ (P.fill D z).opts (0 + i.val) :=
    eventually_all.mpr (fun _ => P.close_opts D z _)
  filter_upwards [r] with y h
  intro t
  have e := h ⟨residue D.M t,residue_lt D.pos t⟩
  rw [Room.congr_phase _ (dvd_refl _) D.pos,Room.congr_phase _ (dvd_refl _) D.pos,zero_add] at e
  exact e

def disk : C(Scores,D.Space) := ⟨P.fill D,P.continuous D⟩

end Panel
end Dial

end
end Circuit
end OrientedLatticeShift
