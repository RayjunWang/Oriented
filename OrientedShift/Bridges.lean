import OrientedShift.Inputs

/-! Changing the input by detours along safe lines. Each coordinate
change has a well-defined group label, and these labels telescope under
translation. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Ribbon
open Trace Tokens Sites Grid Coding Charts

noncomputable section

variable {N k D : ℕ} [NeZero N] {V : Type} {E : Network V} {R : Fin k → Fin k → Prop}
  {S : Label N → Prop} {x y : Field N} {i : Index N} {a b : Label N}

structure Period (F : Rule 3 R) (N : ℕ) : Prop where
  guard : 2*F.guard ≤ N
  radius : 2*(2*F.radius+4)+1 < N

namespace Period

variable {F : Rule 3 R} (P : Period F N) (A : Routes R E D)

def chart (P : Period F N) (A : Routes R E D) :
    Chart (Index N) (Label N) L (B (RingSite N) E) where
  read x := potential A (paint F x)
  safe := Safe (2*F.radius+4)
  common := safe_two P.radius

theorem flat : Compatible (mix N) (P.chart A) := by
  intro S h x y i hx hy l p hp
  have sx := paint_legal F h hx P.guard
  have sy := paint_legal F h hy P.guard
  let f := (P.chart A).read
  apply safe_constant (f := fun t => f x t * (f y t)⁻¹) P.radius _ _ _
    ((P.chart A).common i i).choose_spec.1 hp
  · intro t
    dsimp only [f,chart]
    rw [pot_diag,pot_diag]
  · intro t ht
    dsimp only [f,chart]
    rw [pot_east sx (paint_cycle _ _),pot_east sy (paint_cycle _ _),
      (safe_edges F A l ht).1,mul_inv_rev]
    simp [mul_assoc]
  intro t ht
  dsimp only [f,chart]
  rw [pot_north (paint_cycle _ _),pot_north (paint_cycle F y),
    (safe_edges F A l ht).2,mul_inv_rev]
  simp [mul_assoc]

theorem edge_legal (hs : (mix N).clique S) (hx : Charts.In S x) (hy : Charts.In S y)
    (h : Apart i x y) :
    Legal (motion _ E) ((P.chart A).step i x y)
      (state A (paint F x) 0) (state A (paint F y) 0) := by
  let p := ((P.chart A).common i i).choose
  have hp : Safe (2*F.radius+4) i p := ((P.chart A).common i i).choose_spec.1
  have l := pot_legal (paint_legal F hs hx P.guard) (paint_cycle _ _) A p
  have r := pot_legal (paint_legal F hs hy P.guard) (paint_cycle _ _) A p
  rw [safe_state F A h hp] at l
  exact l.mul r.inv

theorem path_legal {g : B (RingSite N) E} (hs : (mix N).clique S)
    (h : Charts.Path (P.chart A) S x y g) :
    Legal (motion _ E) g (state A (paint F x) 0) (state A (paint F y) 0) := by
  induction h with
  | nil => simp
  | cons i e l p ih => exact (P.edge_legal A hs e p.start l).mul ih

theorem direct_legal (h : (mix N).pair a b) :
    Legal (motion _ E) (direct (P.chart A) a b)
      (state A (paint F (Charts.const _ a)) 0) (state A (paint F (Charts.const _ b)) 0) :=
  P.path_legal A (pair_ok h) (direct_path _ (.inl rfl) (.inr rfl))

theorem bridge_legal (a b : Label N) :
    Legal (motion _ E) (bridge (mix N) (P.chart A) a b)
      (state A (paint F (Charts.const _ a)) 0) (state A (paint F (Charts.const _ b)) 0) := by
  obtain ⟨t,at',bt,_,_⟩ := (mix N).hub a b a b
  rw [(P.flat A).bridge_eq at' bt]
  exact (P.direct_legal A at').mul (P.direct_legal A ((mix N).symm bt))

def moved (g : L) (S : Label N → Prop) (b : Label N) := ∃ a, S a ∧ translateLabel g a = b

omit [NeZero N] in
theorem moved_clique (g : L) (h : (mix N).clique S) : (mix N).clique (moved g S) := by
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  exact translate_pair g (h a b ha hb)

omit [NeZero N] in
theorem moved_in (g : L) (h : Charts.In S x) : Charts.In (moved g S) (moveField g x) :=
  fun _ => ⟨_,h _,rfl⟩

omit [NeZero N] in
theorem moved_apart (g : L) (e : Apart i x y) :
    Apart (i+index N g) (moveField g x) (moveField g y) := by
  intro j hj
  unfold moveField
  rw [e _ (fun h => hj (sub_eq_iff_eq_add.mp h))]

def prefixMotion (A : Routes R E D) (F : Rule 3 R) (x : Field N) (g : L) : B (RingSite N) E :=
  potential A (paint F (moveField g x)) g

theorem edge_translate (hs : (mix N).clique S) (hx : Charts.In S x) (hy : Charts.In S y)
    (h : Apart i x y) (g : L) :
    (P.chart A).step (i+index N g) (moveField g x) (moveField g y) =
      prefixMotion A F x g * spin (height N g) ((P.chart A).step i x y) *
        (prefixMotion A F y g)⁻¹ := by
  obtain ⟨p,hp,_⟩ := safe_two P.radius i i
  rw [P.flat A _ hs hx hy h p hp,P.flat A _ (moved_clique g hs) (moved_in g hx)
    (moved_in g hy) (moved_apart _ h) (p+g) (hp.shift _)]
  simp only [Chart.gap,chart,prefixMotion]
  rw [pot_translate (paint_legal F hs hx P.guard) (paint_cycle _ _) A g (paint_shift F x g),
    pot_translate (paint_legal F hs hy P.guard) (paint_cycle _ _) A g (paint_shift F y g)]
  simp [map_mul,map_inv,mul_inv_rev,mul_assoc]

theorem path_translate {v : B (RingSite N) E} (hs : (mix N).clique S)
    (h : Charts.Path (P.chart A) S x y v) (g : L) :
    Charts.Path (P.chart A) (moved g S) (moveField g x) (moveField g y)
      (prefixMotion A F x g * spin (height N g) v * (prefixMotion A F y g)⁻¹) := by
  induction h with
  | nil e =>
    rw [map_one,mul_one,mul_inv_cancel]
    exact .nil (moved_in _ e)
  | cons i e l p ih =>
    have q := Charts.Path.cons _ (moved_in _ e) (moved_apart _ l) ih
    rw [P.edge_translate A hs e p.start l g] at q
    simpa only [map_mul,mul_assoc,inv_mul_cancel_left] using q

def base (F : Rule 3 R) (a : Label N) := paint F (Charts.const (Index N) a)

omit [NeZero N] in
theorem base_legal (P : Period F N) (a : Label N) : LegalColor R (base F a) :=
  paint_legal F (pair_ok ((mix N).refl a)) (fun _ => .inl rfl) P.guard

theorem base_cycle (F : Rule 3 R) (a : Label N) : Cycle N (base F a) := paint_cycle _ _

theorem base_move (F : Rule 3 R) (a : Label N) (g p : L) :
    base F (translateLabel g a) (p+g) = base F a p := paint_shift F (Charts.const _ a) g p

def routeTo (A : Routes R E D) (F : Rule 3 R) (a : Label N) (g : L) : B (RingSite N) E :=
  potential A (base F (translateLabel g a)) g

theorem direct_translate (h : (mix N).pair a b) (g : L) :
    direct (P.chart A) (translateLabel g a) (translateLabel g b) =
      routeTo A F a g * spin (height N g) (direct (P.chart A) a b) * (routeTo A F b g)⁻¹ := by
  have hc := pair_ok h
  have p := P.path_translate A hc (direct_path _ (.inl rfl) (.inr rfl)) g
  have q := direct_path (P.chart A) (S := moved g (Pair a b)) (a := translateLabel g a)
    (b := translateLabel g b) ⟨a,.inl rfl,rfl⟩ ⟨b,.inr rfl,rfl⟩
  exact q.unique p (P.flat A _ (moved_clique g hc))

theorem bridge_translate (a b : Label N) (g : L) :
    bridge (mix N) (P.chart A) (translateLabel g a) (translateLabel g b) =
      routeTo A F a g * spin (height N g) (bridge (mix N) (P.chart A) a b) *
        (routeTo A F b g)⁻¹ := by
  obtain ⟨t,a₀,b₀,_,_⟩ := (mix N).hub a b a b
  rw [(P.flat A).bridge_eq (translate_pair g a₀) (translate_pair g b₀),
    P.direct_translate A a₀,P.direct_translate A ((mix N).symm b₀),(P.flat A).bridge_eq a₀ b₀]
  simp [mul_assoc]

theorem route_add (P : Period F N) (a : Label N) (g h : L) :
    routeTo A F a (g+h) = routeTo A F (translateLabel h a) g *
      spin (height N g) (routeTo A F a h) := by
  unfold routeTo
  rw [← translate_plus,add_comm g h]
  exact pot_translate (P.base_legal _) (base_cycle _ _) A g (base_move F _ _) h

/-- Move the input first, then the path. -/
def coc (P : Period F N) (A : Routes R E D) (a : Label N) (g : L) : B (RingSite N) E :=
  bridge (mix N) (P.chart A) a (translateLabel g a) * routeTo A F a g

theorem system (a : Label N) :
    Transport (height N) (state A (base F a) 0) (P.coc A a) where
  valid := valid_state (P.base_legal _) (base_cycle _ _) _ _
  legal g := by
    have h := P.bridge_legal A a (translateLabel g a)
    have e := pot_legal (P.base_legal (translateLabel g a)) (base_cycle _ _) A g
    have eq := state_translate (N := N) A g (base_move F a g) 0
    rw [zero_add] at eq
    rw [← eq]
    exact h.mul e
  cocycle g h := by
    unfold coc
    rw [P.route_add A,← translate_plus,
      ← (P.flat A).join a (translateLabel g a) (translateLabel g (translateLabel h a)),
      P.bridge_translate A]
    simp only [map_mul,mul_assoc,inv_mul_cancel_left]

theorem period_eq (a : Label N) (p : L) :
    P.coc A a (N • p) = potential A (base F a) (N • p) := by
  rw [coc,routeTo,translate_period,(P.flat A).one,one_mul]

theorem extract (A : Routes R E D) (P : Period F N) : Short E D := by
  let a : Label N := (0,0)
  have per : P.coc A a (N • diag) = 1 := by
    rw [period_eq]
    suffices ∀ m : ℕ, potential (N := N) A (base F a) (m • diag) = 1 from this N
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul,pot_diag,ih]
  have h (i : Fin 3) : len (P.coc A a (N • basis i)) ≤ N * (2*N*D) := by
    rw [period_eq]
    exact pot_bound (P.base_legal _) (base_cycle _ _) _ _ _
  exact (P.system A a).short (height_step N 0) (height_step N 1) (height_step N 2)
    per (h 0) (h 1) (h 2)

end Period

/-- The motion obstruction. This is the only interface to the
higher-dimensional lower bound needed by the finite certificates. -/
theorem short_motion (A : Routes R E D) (h : ContinuousTo 3 R) : Short E D := by
  obtain ⟨F⟩ := transfer (by decide : 0 < 3) h
  let n := 2*F.guard + 2*(2*F.radius+4) + 2
  have : NeZero n := ⟨by unfold n; omega⟩
  have p : Period F n := ⟨by unfold n; omega,by unfold n; omega⟩
  exact Period.extract A p

end

end Ribbon
end OrientedLatticeShift
