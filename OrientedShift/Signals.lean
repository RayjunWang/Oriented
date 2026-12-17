import OrientedShift.Energy

set_option autoImplicit false
open OrientedLatticeShift.Coding OrientedLatticeShift.Energy

namespace OrientedLatticeShift

namespace Signals

variable {d k : ℕ}

/-- A Boolean signal on three consecutive entries moves one step to the
left on every two-row strip. Each of its two constant subshifts has a
strict rank on pairs. -/
def Transport (R : Fin k → Fin k → Prop) (M : Fin k → Fin k → Fin k → Bool) : Prop :=
  ∀ a b, R a b → ∀ c, R b c → ∀ e, R a e → ∀ f, R b f → R e f →
    ∀ u, R u e → (∃ v, R v a ∧ R v u) → (∃ v, R c v ∧ R f v) →
      M a b c = M u e f

def Increasing (R : Fin k → Fin k → Prop) (M : Fin k → Fin k → Fin k → Bool)
    (L : Bool → Fin k → Fin k → ℕ) : Prop :=
  ∀ a b, R a b → ∀ c, R b c → L (M a b c) a b < L (M a b c) b c

theorem block {R : Fin k → Fin k → Prop} {M : Fin k → Fin k → Fin k → Bool}
    {L : Bool → Fin k → Fin k → ℕ} (ht : Transport R M) (hl : Increasing R M L)
    (hd : 1 < d) : ¬ContinuousTo d R := by
  intro h
  obtain ⟨F⟩ := transfer (by omega : 0 < d) h
  let p := 2 * F.guard + 1
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,hd⟩
  obtain ⟨H,f,hor,vert,start,finish,_⟩ := make_panel F (p := p) (by unfold p; omega)
    (show i ≠ j by simp [i,j])
  let m (x y : ℕ) := M (f x y) (f (x+1) y) (f (x+2) y)
  have step (x y : ℕ) : m (x+1) y = m x (y+1) :=
    ht _ _ (hor (x+1) y) _ (hor (x+2) y) _ (vert (x+1) y) _ (vert (x+2) y)
      (hor (x+1) (y+1)) _ (hor x (y+1)) ⟨_,hor x y, vert x y⟩
      ⟨_,vert (x+3) y,hor (x+2) (y+1)⟩
  have travel (x y : ℕ) : m x y = m (x+y) 0 := by
    induction y generalizing x with
    | zero => rfl
    | succ y ih => rw [← step,ih,show x+1+y = x+(y+1) by omega]
  have per (x : ℕ) : m (x+p) H = m x H := by
    rw [travel (x+p) H,travel x H,add_right_comm x p H]
    unfold m
    rw [add_right_comm (x+H) p 1,add_right_comm (x+H) p 2,start,start,start]
  have per' (x : ℕ) : m (x+(p+1)) H = m x H := by
    unfold m
    rw [add_right_comm x (p+1) 1,add_right_comm x (p+1) 2,finish,finish,finish]
  have const (x : ℕ) : m x H = m 0 H := by
    induction x with
    | zero => rfl
    | succ x ih => rw [← per,show x+1+p = x+(p+1) by omega,per',ih]
  let r (x) := L (m 0 H) (f x H) (f (x+1) H)
  have hr (x : ℕ) : r x < r (x+1) := by
    unfold r
    rw [← const x]
    exact hl _ _ (hor x H) _ (hor (x+1) H)
  have e : r 0 < r (0+(p+1)) := strictMono_nat_of_lt_succ hr (by omega)
  unfold r at e
  rw [add_right_comm 0 (p+1) 1,finish,finish] at e
  exact lt_irrefl _ e

end Signals
end OrientedLatticeShift
