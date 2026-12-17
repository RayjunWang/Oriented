import OrientedShift.Markers

set_option autoImplicit false
open OrientedLatticeShift.Grid

namespace OrientedLatticeShift
namespace Plane

/-- The two blocks 012 and 0345, with the same initial vertex. -/
def W (a b : Fin 6) : Prop :=
  (a,b) ∈ ([(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,0)] : List (Fin 6 × Fin 6))

instance : DecidableRel W := by unfold W; infer_instance
local instance : DecidableRel R7 := by unfold R7; infer_instance

def embed (a : Fin 6) : Fin 7 := a.castSucc
def third (n : ℕ) : Fin 6 := ⟨n%3,by omega⟩

/-- The product table agrees with the four rectangular blocks in Wang's
certificate. -/
def tile (a b : Fin 6) : Fin 7 :=
  let rows : List (List (Fin 7)) :=
    [[0,1,2,3,4,5], [1,2,0,2,0,3], [2,0,1,0,3,1], [3,2,0,1,5,0], [4,0,3,5,0,3], [5,3,1,0,3,1]]
  (rows[a.val]?.getD [])[b.val]?.getD 0

/-- A six-step interpolation from the first word to the second. At a
fixed step the table is a homomorphism on the direct product of W with W. -/
def bridge (a b : Fin 6) (i : ℕ) : Fin 7 :=
  let rows : List (List (List (Fin 7))) :=
   [[[0,1,2,0,1,2,0], [0,1,2,4,5,0,1], [0,6,4,0,3,1,2], [0,1,2,4,5,0,3], [0,6,4,0,3,6,4], [0,6,4,0,3,1,5]],
   [[1,5,0,3,1,2,0], [1,2,0,1,2,0,1], [1,2,4,5,3,1,2], [1,2,0,1,2,0,3], [1,2,0,1,2,6,4], [1,5,0,1,2,4,5]],
   [[2,0,1,2,4,5,0], [2,0,3,4,5,0,1], [2,0,1,2,0,1,2], [2,0,3,4,5,0,3], [2,0,3,2,0,3,4], [2,0,1,2,0,1,5]],
   [[3,1,5,3,1,2,0], [3,2,0,1,2,0,1], [3,2,4,5,3,1,2], [3,2,0,1,2,0,3], [3,2,0,1,2,6,4], [3,4,0,1,2,4,5]],
   [[4,0,1,2,4,5,0], [4,5,0,1,2,0,1], [4,0,6,5,0,1,2], [4,5,0,1,2,0,3], [4,0,6,5,0,3,4], [4,0,6,5,0,1,5]],
   [[5,3,1,2,6,5,0], [5,3,2,4,0,3,1], [5,0,1,2,0,1,2], [5,3,2,4,5,0,3], [5,0,3,2,0,3,4], [5,3,1,2,6,1,5]]]
  ((rows[a.val]?.getD [])[b.val]?.getD [])[i]?.getD 0

theorem tile_comm : ∀ a b, tile a b = tile b a := by decide +kernel
theorem tile_zero : ∀ b, tile 0 b = embed b := by decide +kernel
theorem tile_step : ∀ a a' b, W a a' → R7 (tile a b) (tile a' b) := by decide +kernel

theorem bridge_left : ∀ a b, bridge a b 0 = embed a := by decide +kernel
theorem bridge_right : ∀ a b, bridge a b 6 = embed b := by decide +kernel
theorem bridge_step : ∀ a b, ∀ i : Fin 6, R7 (bridge a b i.val) (bridge a b (i.val+1)) :=
  by decide +kernel

theorem bridge_along : ∀ a a' b b', W a a' → W b b' → ∀ i : Fin 6,
    R7 (bridge a b i.val) (bridge a' b' i.val) := by decide +kernel

theorem bridge_zero : ∀ i : Fin 6, bridge 0 0 i.val = embed (third i.val) := by decide +kernel

theorem bridge_cross : ∀ i j : Fin 6,
    bridge (third i.val) (third i.val) j.val =
      bridge (third j.val) (third j.val) i.val := by decide +kernel


structure Band where
  now : Fin 6
  back : Fin 6
  slot : Option (Fin 6)

def Pinned (x : Band) : Prop :=
  ∀ i, x.slot = some i → x.now = third i.val ∧ x.back = third i.val

def side (x y : Band) : Fin 7 :=
  match y.slot with
  | none => tile x.now y.now
  | some i => bridge x.back x.now i.val

def join (x y : Band) : Fin 7 :=
  match x.slot with
  | none => side x y
  | some i => bridge y.back y.now i.val

theorem join_comm {x y : Band} (hx : Pinned x) (hy : Pinned y) :
    join x y = join y x := by
  cases a : x.slot <;> cases b : y.slot <;> simp only [join,side,a,b]
  · exact tile_comm _ _
  · obtain ⟨e,f⟩ := hx _ a
    obtain ⟨u,v⟩ := hy _ b
    rw [e,f,u,v]
    exact bridge_cross _ _

theorem side_pin {x y : Band} (hx : x.now = 0 ∧ x.back = 0) (hy : Pinned y) :
    side x y = embed y.now := by
  cases h : y.slot with
  | none => simp [side,h,hx.1,tile_zero]
  | some i => simp [side,h,hx.1,hx.2,(hy i h).1,bridge_zero]

theorem side_step {x u y : Band} (e : W x.now u.now) (f : W x.back u.back) :
    R7 (side x y) (side u y) := by
  cases h : y.slot with
  | none => simp only [side,h]; exact tile_step _ _ _ e
  | some i => simp only [side,h]; exact bridge_along _ _ _ _ f e i

/-- The three ways a unit step can meet a transition interval. -/
def RegularStep (x y u v : Band) : Prop :=
  (x.slot = none ∧ u.slot = none ∧ y.now = v.now ∧
    (y.slot = v.slot ∨ (u.now = 0 ∧ u.back = 0))) ∨
  (x.slot = none ∧ u.slot = some 0 ∧ y.now = v.back) ∨
  (∃ i, x.slot = some i ∧ y.now = v.now ∧
    ((∃ j, u.slot = some j ∧ j.val = i.val + 1 ∧ y.back = v.back) ∨
      (i.val + 1 = 6 ∧ u.slot = none ∧ u.now = 0 ∧ u.back = 0)))

theorem join_step {x y u v : Band} (e : W x.now u.now) (f : W x.back u.back)
    (hy : Pinned y) (hu : Pinned u) (hv : Pinned v) (h : RegularStep x y u v) :
    R7 (join x y) (join u v) := by
  rcases h with ⟨a,b,c,l⟩ | ⟨a,b,c⟩ | ⟨i,a,c,l⟩
  · have same : side u v = side u y := by
      rcases l with h|h
      · simp [side,h,c]
      rw [side_pin h hv,side_pin h hy,c]
    simp only [join,a,b,same]
    exact side_step e f
  · have z := hu 0 b
    have he : side u y = embed v.back := by rw [side_pin z hy,c]
    simp only [join,a,b,Fin.val_zero,bridge_left,← he]
    exact side_step e f
  · have hstep := bridge_step y.back y.now i
    rcases l with ⟨j,b,hj,hb⟩|⟨hi,b,hz⟩
    · simp only [join,a,b,hj,← hb,← c]
      exact hstep
    · rw [hi,bridge_right,c] at hstep
      simp only [join,a,b,side_pin hz hv,c]
      exact hstep

/-- A path of length ten to zero from each state of W. -/
def ramp (a : Fin 6) (t : ℕ) : Fin 6 :=
  let rows : List (List (Fin 6)) := [
    [0,1,2,0,1,2,0,3,4,5,0], [1,2,0,3,4,5,0,3,4,5,0],
    [2,0,1,2,0,1,2,0,1,2,0], [3,4,5,0,1,2,0,3,4,5,0],
    [4,5,0,3,4,5,0,3,4,5,0], [5,0,1,2,0,1,2,0,1,2,0]]
  (rows[a.val]?.getD [])[t]?.getD 0

theorem ramp_start : ∀ a, ramp a 0 = a := by decide +kernel
theorem ramp_end : ∀ a, ramp a 10 = 0 := by decide +kernel
theorem ramp_step : ∀ a, ∀ t : Fin 10, W (ramp a t.val) (ramp a (t.val+1)) :=
  by decide +kernel

def periodic (x : ℤ) : Fin 6 := ⟨(x%3).toNat,by omega⟩

theorem periodic_step (x : ℤ) : W (periodic x) (periodic (x+1)) := by
  have e : (periodic x = 0 ∧ periodic (x+1) = 1) ∨
      (periodic x = 1 ∧ periodic (x+1) = 2) ∨ (periodic x = 2 ∧ periodic (x+1) = 0) := by
    simp only [Fin.ext_iff,periodic]
    omega
  rcases e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide

def append (f : ℤ → Fin 6) (p x : ℤ) : Fin 6 :=
  if x < p-10 then f x else if x ≤ p then ramp (f (p-10)) (x-(p-10)).toNat
  else periodic (x-p)

theorem append_old (f : ℤ → Fin 6) {p x : ℤ} (hx : x ≤ p-10) :
    append f p x = f x := by
  rcases lt_or_eq_of_le hx with h|rfl
  · simp [append,h]
  · simp [append,ramp_start]

theorem append_new (f : ℤ → Fin 6) {p x : ℤ} (hx : p ≤ x) :
    append f p x = periodic (x-p) := by
  rcases lt_or_eq_of_le hx with h|h
  · simp [append,show ¬x < p-10 by omega,not_le.mpr h]
  subst x
  rw [append,if_neg (by omega),if_pos le_rfl, show (p-(p-10)).toNat = 10 by omega,
    ramp_end,sub_self]
  rfl

theorem append_W {f : ℤ → Fin 6} (hf : ∀ x, W (f x) (f (x+1))) (p x : ℤ) :
    W (append f p x) (append f p (x+1)) := by
  by_cases hlo : x < p-10
  · rw [append_old f hlo.le,append_old f (by omega)]
    exact hf x
  by_cases hhi : p ≤ x
  · rw [append_new f hhi,append_new f (by omega),show x+1-p = x-p+1 by omega]
    exact periodic_step _
  have e : (x+1-(p-10)).toNat = (x-(p-10)).toNat+1 := by omega
  simp only [append,if_neg hlo,if_pos (show x ≤ p by omega),
    if_neg (show ¬x+1 < p-10 by omega),if_pos (show x+1 ≤ p by omega),e]
  exact ramp_step (f (p-10)) ⟨(x-(p-10)).toNat,by omega⟩

def Spaced (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → a+20 ≤ b

def Word (S : Finset ℤ) (w : ℤ → Fin 6) : Prop :=
  (∀ x, W (w x) (w (x+1))) ∧ ∀ a ∈ S, ∀ t : ℕ, t ≤ 6 → w (a+t) = third t

theorem words (S : Finset ℤ) (hs : Spaced S) : ∃ w, Word S w := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨periodic,periodic_step,by simp⟩
  | @insert p S hmax ih =>
    have hsub : Spaced S := fun a ha b hb => hs a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb)
    obtain ⟨f,hf,fg⟩ := ih hsub
    refine ⟨append f p,append_W hf p,?_⟩
    intro a ha t ht
    rcases Finset.mem_insert.mp ha with rfl|ha
    · rw [append_new _ (by omega)]
      apply Fin.ext
      simp only [periodic,third]
      omega
    · have e := hs a (Finset.mem_insert_of_mem ha) p (Finset.mem_insert_self _ _) (hmax a ha)
      rw [append_old _ (by omega)]
      exact fg a ha t ht

end Plane
end OrientedLatticeShift
