import OrientedShift.Extremes

/-! Bounding connected components of ties on the infinite lattice.
The key for a letter stays fixed on a walk of that letter. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Dial
open Leg


open Grid Relation

variable {d : ℕ} (D : Dial d) (t : ℤ) (z : Scores)

def key (j : Fin 3) (u : Lattice d) : Lattice d :=
  fun i => u i + if D.label i (t+D.χ u) = j then 1 else 0

theorem key_step (u : Lattice d) (i : Fin d) :
    D.key t (D.label i (t+D.χ u)) u =
      D.key t (D.label i (t+D.χ u)) (u+basis i) := by
  funext k
  simp only [key,Pi.add_apply,map_add,← add_assoc]
  by_cases e : k = i
  · subst k
    rw [if_pos rfl,if_neg (D.change i (t+D.χ u)).symm]
    simp [basis]
  have p : D.label k (t+D.χ u+D.χ (basis i)) = D.label k (t+D.χ u) := by
    unfold label
    rw [read_fixed _ k _ e]
  simp only [p,basis,if_neg e,add_zero]

def value (u : Lattice d) := D.score (t+D.χ u) z

def Link (u v : Lattice d) := ∃ j, D.key t j u = D.key t j v ∧
    Line (D.value t z u) j ∧ Line (D.value t z v) j

variable {D t z} {u v : Lattice d} {j : Fin 3}

theorem Link.symm (e : D.Link t z u v) : D.Link t z v u := by
  obtain ⟨a,h,k,l⟩ := e
  exact ⟨a,h.symm,l,k⟩

theorem key_near (h : D.key t j u = D.key t j v) : δ v u ≤ 1 := by
  apply δ_le.mpr
  intro i
  have e := congrFun h i
  unfold key at e
  split_ifs at e <;> omega

theorem flat_key (h : D.key t j u = D.key t j v)
    (p : Flat (D.value t z u)) (q : Flat (D.value t z v)) : u = v := by
  have c : D.count (t+D.χ u) = D.count (t+D.χ v) := by
    funext a
    have e := p a 2
    have f := q a 2
    simp only [value,score,count_zero,Int.cast_zero] at e f
    apply Int.cast_injective (α := ℝ)
    linarith
  funext i
  have e := congrFun h i
  simp only [key,label,D.count_inj i c] at e
  exact add_right_cancel e

/-- If the letter changed, the last run began at a flat vertex.
Two flat vertices on that run necessarily coincide. -/
def Trace (D : Dial d) (t : ℤ) (z : Scores) (u v : Lattice d) :=
  v = u ∨ ∃ m j, (m = u ∨ Flat (D.value t z m)) ∧ δ m u ≤ 1 ∧
    D.key t j m = D.key t j v ∧ Line (D.value t z v) j

theorem record (h : ReflTransGen (D.Link t z) u v) : D.Trace t z u v := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail v w _ e ih =>
    obtain ⟨k,hk,p,q⟩ := e
    right
    rcases ih with rfl|⟨m,j,r,b,a,s⟩
    · exact ⟨_,k,Or.inl rfl,by simp,hk,q⟩
    by_cases l : j = k
    · subst j
      exact ⟨m,k,r,b,a.trans hk,q⟩
    have f := meet s p l
    refine ⟨v,k,Or.inr f,?_,hk,q⟩
    rcases r with rfl|g
    · exact key_near a
    rw [← flat_key a g f]
    exact b

theorem diameter (h : ReflTransGen (D.Link t z) u v) : δ v u ≤ 2 := by
  rcases record h with rfl|⟨m,j,_,b,e,_⟩
  · simp
  have p := δ_triangle v m u
  have q := key_near e
  omega

end Dial

end
end Circuit
end OrientedLatticeShift
