import OrientedShift.Room

/-! Canonical edges in the space of choices. Every path in a principal
down-set is determined up to homotopy by its endpoints. -/

set_option autoImplicit false
open scoped unitInterval
namespace OrientedLatticeShift
namespace Circuit
noncomputable section
namespace Room
open Leg


open Filter Set Classical
open scoped Topology

variable {d M : ℕ} {χ : Lattice d →+ ℤ} {a b c u v : Room χ M}

def rise (e : a ≤ b) : Path a b where
  toFun t := if t = 1 then b else a
  source' := by simp
  target' := by simp
  continuous_toFun := by
    apply cont
    intro t
    by_cases h : t = 1
    · simp only [h,if_true]
      exact Eventually.of_forall (fun s => by split <;> first | exact le_rfl | exact e)
    filter_upwards [isOpen_ne.mem_nhds h] with s hs
    simp only [if_neg h,if_neg hs,le_refl]

theorem rise_spec (e : a ≤ b) (t : I) : rise e t = if t = 1 then b else a := rfl

theorem rise_bound (e : a ≤ b) (t : I) : rise e t ≤ b := by
  rw [rise_spec]
  split
  · exact le_rfl
  exact e

theorem to_top (p : Path a b) (e : a ≤ u) (f : b ≤ u) (h : ∀ t, p t ≤ u) :
    seg p * seg (rise f) = seg (rise e) := by
  let H (s : I × I) : Room χ M := if s.1 = 1 then u else p s.2
  have o : Continuous H := by
    apply cont
    intro s
    unfold H
    by_cases k : s.1 = 1
    · simp only [k,if_true]
      exact Eventually.of_forall (fun z => by split <;> first | exact le_rfl | exact h _)
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds k,
      below (p.continuous.comp continuous_snd) s] with z hz he
    simpa only [Function.comp_apply,if_neg k,if_neg (show z.1 ≠ 1 from hz)] using he
  have j := diagram ⟨H,o⟩ p (rise f) (rise e) (Path.refl u)
    (by intro t; simp [H]) (by intro t; simp [H,rise_spec])
    (by intro t; simp [H,rise_spec]) (by intro t; simp [H])
  rwa [seg_const,stop_right (dst_seg _)] at j

def roof (e : a ≤ u) (f : b ≤ u) := seg (rise e) * (seg (rise f))⁻¹

theorem join_roof (e : a ≤ u) (f : b ≤ u) (g : c ≤ u) :
    roof e f * roof f g = roof e g := by
  unfold roof
  rw [← assoc (dst_mul (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl))
    (show (seg (rise f)).dst = ((seg (rise g))⁻¹).src from rfl)]
  rw [assoc (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl) (dst_inv _),
    inv_mul,stop_right (by rfl)]

theorem under (e : a ≤ u) (f : b ≤ u) (k : u ≤ v) :
    roof e f = roof (e.trans k) (f.trans k) := by
  unfold roof
  rw [← to_top (rise e) (e.trans k) k (fun t => (rise_bound e t).trans k),
    ← to_top (rise f) (f.trans k) k (fun t => (rise_bound f t).trans k),
    inv_product (show (seg (rise f)).dst = (seg (rise k)).src from rfl),
    ← assoc (show (seg (rise e) * seg (rise k)).dst = ((seg (rise k))⁻¹).src from
      dst_mul (by rfl)) (show ((seg (rise k))⁻¹).dst = ((seg (rise f))⁻¹).src from rfl),
    cancel_right (show (seg (rise e)).dst = (seg (rise k)).src from rfl)]

def Shared (a b : Room χ M) := ∃ u, a ≤ u ∧ b ≤ u

theorem least_cover (h : Shared a b) : ∃ c, a ≤ c ∧ b ≤ c ∧ ∀ u, a ≤ u → b ≤ u → c ≤ u := by
  obtain ⟨u,e,f⟩ := h
  let S : Options := fun t => a.opts t ∪ b.opts t
  have g (t) : S t ⊆ u.opts t := union_subset (e t) (f t)
  have safe : Safe χ S := by
    intro t x y r
    have k (w z : Lattice d) (l : Trouble χ S t w z) : Trouble χ u.opts t w z := by
      obtain ⟨i,j,p,m,q,o⟩ := l
      exact ⟨i,j,g _ p,m,g _ q,o⟩
    exact u.safe t x y (Relation.ReflTransGen.mono (fun _ _ => Or.imp (k _ _) (k _ _)) _ _ r)
  let c : Room χ M := ⟨S,fun t => by simp [S,a.per,b.per],
    ⟨a.choose,fun t => Or.inl (a.allowed t),a.follows⟩,safe⟩
  exact ⟨c,fun _ => subset_union_left,fun _ => subset_union_right,
    fun _ i j t => union_subset (i t) (j t)⟩

def jump (a b : Room χ M) : Leg (Room χ M) :=
  if h : Shared a b then roof (least_cover h).choose_spec.1 (least_cover h).choose_spec.2.1
  else stop a

theorem via_top (e : a ≤ u) (f : b ≤ u) : jump a b = roof e f := by
  have h : Shared a b := ⟨_,e,f⟩
  rw [jump,dif_pos h]
  exact under _ _ ((least_cover h).choose_spec.2.2 _ e f)

theorem jumps (h : Shared a b) : (jump a b).src = a ∧ (jump a b).dst = b := by
  obtain ⟨u,e,f⟩ := h
  rw [via_top e f,roof,src_mul,dst_mul (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl)]
  exact ⟨rfl,rfl⟩

theorem flip (h : Shared a b) : jump b a = (jump a b)⁻¹ := by
  obtain ⟨u,e,f⟩ := h
  rw [via_top e f,via_top f e,roof,roof,
    inv_product (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl),Leg.inv_inv]

theorem along (e : a ≤ u) (f : b ≤ u) (g : c ≤ u) :
    jump a b * jump b c = jump a c := by
  rw [via_top e f,via_top f g,via_top e g,join_roof]

theorem as_path (p : Path a b) (h : ∀ t, p t ≤ u) : seg p = jump a b := by
  have e : a ≤ u := p.source ▸ h 0
  have f : b ≤ u := p.target ▸ h 1
  rw [via_top e f,roof,← to_top p e f h,cancel_right (show (seg p).dst = (seg (rise f)).src from rfl)]

theorem move_rise (n : ℕ) (e : a ≤ u) :
    (clock χ M).move n (seg (rise e)) = seg (rise (slide_mono n e)) := by
  rw [Wheel.move,← seg_map]
  apply Leg.of_eq
  intro t
  change slide n (rise e t) = _
  rw [rise_spec,rise_spec]
  split <;> rfl

theorem move_jump (n : ℕ) (h : Shared a b) :
    (clock χ M).move n (jump a b) = jump (slide n a) (slide n b) := by
  obtain ⟨u,e,f⟩ := h
  rw [via_top e f,via_top (slide_mono n e) (slide_mono n f),roof,roof,Wheel.move,
    push_mul _ (show (seg (rise e)).dst = ((seg (rise f))⁻¹).src from rfl),push_inv]
  exact congrArg₂ (· * ·) (move_rise n e) (congrArg Inv.inv (move_rise n f))

end Room

end
end Circuit
end OrientedLatticeShift
