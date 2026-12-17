import OrientedShift.Sites
import Mathlib.Tactic.Ring

/-! Extracting a short motion of three tokens from periodic transport.
The additive index group will be the lattice. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Sites
open Trace Tokens

noncomputable section

variable {N D : ℕ} {V : Type} {E : Network V} {Λ : Type} [AddCommGroup Λ]
  {H : Λ →+ RingSite N} {U : RingSite N → V} {P : Λ → B (RingSite N) E}

structure Transport (H : Λ →+ RingSite N) (U : RingSite N → V) (P : Λ → B (RingSite N) E) :
    Prop where
  valid : Valid U
  cocycle : ∀ g h, P (g+h) = P g * spin (H g) (P h)
  legal : ∀ g, Legal (motion (RingSite N) E) (P g) U (roll (H g) U)

namespace Transport

theorem zero (p : Transport H U P) : P 0 = 1 := by
  have h := p.cocycle 0 0
  rw [zero_add,map_zero,spin_zero] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

theorem power (p : Transport H U P) (g : Λ) (n : ℕ) :
    P (n • g) = twisted (spin (H g)) (P g) n := by
  induction n with
  | zero => rw [zero_smul,p.zero,twisted]
  | succ n ih => rw [succ_nsmul',p.cocycle,ih,twisted]

theorem len_power (p : Transport H U P) (g : Λ) (n : ℕ) :
    len (P (n • g)) ≤ n * len (P g) := by
  induction n with
  | zero => simp [p.zero]
  | succ n ih =>
    rw [succ_nsmul,p.cocycle,Nat.succ_mul n]
    refine Nat.le_trans (len_mul _ _) ?_
    rw [spin_len]; exact Nat.add_le_add_right ih _

def change (P : Λ → B (RingSite N) E) (H : Λ →+ RingSite N) (z : B (RingSite N) E)
    (g : Λ) : B (RingSite N) E := z⁻¹ * P g * spin (H g) z

theorem at_state {z : B (RingSite N) E} {Y : RingSite N → V} (p : Transport H U P)
    (h : Legal (motion (RingSite N) E) z U Y) : Transport H Y (change P H z) where
  valid := end_valid h p.valid
  legal g := (h.inv.mul (p.legal g)).mul (roll_legal _ h)
  cocycle g k := by
    unfold change
    rw [p.cocycle,map_add,spin_add,map_mul,map_mul,map_inv]
    simp [mul_assoc]

theorem change_len (z : B (RingSite N) E) (H : Λ →+ RingSite N)
    (P : Λ → B (RingSite N) E) (g : Λ) :
    len (change P H z g) ≤ 2*len z + len (P g) := by
  unfold change
  have a := len_mul z⁻¹ (P g)
  rw [len_inv] at a
  have b := len_mul (z⁻¹ * P g) (spin (H g) z)
  rw [spin_len] at b
  omega

end Transport

/-- A transport with a uniform additive allowance after a base change. -/
def Bounded (P : Λ → B (RingSite N) E) (D : ℕ) (g : Λ) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, len (P ((N*n) • g)) ≤ c + N * ((2*D*N)*n)

theorem Transport.bounded (p : Transport H U P) (z : B (RingSite N) E)
    {g : Λ} (e : len (P (N • g)) ≤ N * (2*N*D)) :
    Bounded (Transport.change P H z) D g := by
  refine ⟨2*len z,fun n => ?_⟩
  refine (Transport.change_len z H P _).trans (Nat.add_le_add_left ?_ _)
  rw [Nat.mul_comm N n,mul_smul]
  exact (p.len_power _ n).trans ((Nat.mul_le_mul_left _ e).trans (by apply le_of_eq; ring))

variable [NeZero N]

theorem Transport.normalize (p : Transport H U P) (η : Λ) (ht : H η = 3)
    (period : P (N • η) = 1) :
    ∃ (z : B (RingSite N) E) (x : Frame V),
      Legal (motion (RingSite N) E) z U (repeatFrame N x) ∧
      Transport.change P H z η = 1 := by
  have l := p.legal η
  rw [ht] at l
  rw [p.power,ht] at period
  obtain ⟨z,y,hz,h,e⟩ := straighten (NeZero.pos N) (covers_rot (3 : RingSite N))
    (no_flip _) spin_three_period l period
  obtain ⟨x,rfl⟩ := repeat_of_fixed (end_valid hz p.valid) e
  exact ⟨z,x,hz,by unfold Transport.change; rw [ht]; exact h⟩

theorem Transport.descend (p : Transport H U P) (η : Λ) (ht : H η = 3) (h : P η = 1) :
    ∃ F : Λ → B J E, ∀ g, (expand E N).hom (F g) = P g := by
  suffices hs : ∀ g, ∃ k, (expand E N).hom k = P g from Classical.axiomOfChoice hs
  intro g
  have k := p.cocycle η g
  rw [add_comm,p.cocycle,h,ht,one_mul,map_one,mul_one] at k
  exact (orbit E N).range (NeZero.pos N) _ k.symm

variable {x : Frame V} {F : Λ → B J E}

def moveAt (F : Λ → B J E) (g : Λ) : G (Edge E) := (erase E).hom (F g)

theorem Transport.compact_add (p : Transport H U P)
    (f : ∀ g, (expand E N).hom (F g) = P g) (g h : Λ) :
    moveAt F (g+h) = moveAt F g * moveAt F h := by
  have eq : F (g+h) = F g * spin (lane N (H g)) (F h) := by
    apply (expand E N).injective (NeZero.pos N)
    rw [f,p.cocycle,map_mul,← spin_expand,f,f]
  unfold moveAt
  rw [eq,map_mul,erase_spin]

theorem Transport.compact_zero (_p : Transport H U P)
    (f : ∀ g, (expand E N).hom (F g) = P g) {g : Λ} (e : P g = 1) :
    moveAt F g = 1 := by
  have eq : F g = 1 := (expand E N).injective (NeZero.pos N) (by rw [f,e,map_one])
  simp [moveAt,eq]

theorem Transport.compact_pow (p : Transport H U P)
    (f : ∀ g, (expand E N).hom (F g) = P g) (g : Λ) (n : ℕ) :
    moveAt F (n • g) = (moveAt F g)^n := by
  induction n with
  | zero => rw [zero_smul,p.compact_zero f p.zero,pow_zero]
  | succ n ih => rw [succ_nsmul,p.compact_add f,ih,pow_succ]

theorem Transport.compact_legal (p : Transport H (repeatFrame N x) P)
    (f : ∀ g, (expand E N).hom (F g) = P g) {g : Λ} (e : H g = 1) :
    Legal (tokens E) (moveAt F g) x (turn x) := by
  have l := p.legal g
  rw [← f,e,repeat_roll] at l
  exact collapse l

theorem Transport.compact_bound (p : Transport H U P)
    (f : ∀ g, (expand E N).hom (F g) = P g) {g : Λ} (e : Bounded P D g) :
    Bound (moveAt F g) D := by
  obtain ⟨c,hc⟩ := e
  have hN := NeZero.pos N
  refine ⟨N,c,hN,fun n => ?_⟩
  apply (Nat.mul_le_mul_left_iff hN).mp
  rw [← p.compact_pow f,Nat.mul_add N c]
  have h : c ≤ N*c := by simpa only [one_mul] using Nat.mul_le_mul_right c (show 1 ≤ N from hN)
  refine (Nat.mul_le_mul_left N ((erase E).short (F _))).trans ?_
  rw [← (expand E N).length,f]
  exact (hc n).trans (Nat.add_le_add_right h _)

theorem Transport.short (p : Transport H U P) {a b c : Λ}
    (ha : H a = 1) (hb : H b = 1) (hc : H c = 1)
    (period : P (N • (a+b+c)) = 1)
    (ba : len (P (N • a)) ≤ N*(2*N*D))
    (bb : len (P (N • b)) ≤ N*(2*N*D))
    (bc : len (P (N • c)) ≤ N*(2*N*D)) : Short E D := by
  have ht : H (a+b+c) = 3 := by rw [map_add,map_add,ha,hb,hc]; ring
  obtain ⟨z,x,hz,he⟩ := p.normalize _ ht period
  have q := p.at_state hz
  obtain ⟨F,hf⟩ := q.descend _ ht he
  apply short_of_three (q.compact_legal hf ha) (q.compact_legal hf hb) (q.compact_legal hf hc)
  · show _ * _ = _ * _
    rw [← q.compact_add hf,← q.compact_add hf,add_comm]
  · rw [← q.compact_add hf,← q.compact_add hf]
    exact q.compact_zero hf he
  · exact q.compact_bound hf (p.bounded z ba)
  · exact q.compact_bound hf (p.bounded z bb)
  exact q.compact_bound hf (p.bounded z bc)

end

end Sites
end OrientedLatticeShift
