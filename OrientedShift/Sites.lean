import OrientedShift.Tokens
import OrientedShift.Expansion
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! Motion on a cyclic word with 3N sites. The projection modulo three
groups together the simultaneous copies of a move. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Sites
open Trace Tokens

noncomputable section

abbrev RingSite (N : ℕ) := ZMod (3*N)
abbrev J := ZMod 3

variable {N : ℕ} [NeZero N] {V : Type} {E : Network V}

variable {I : Type} [AddCommGroup I] [One I]

@[ext] structure Slot (I : Type) {V : Type} (E : Network V) where
  pos : I
  move : Edge E

def Near (i j : I) := i = j+1 ∨ j = i+1

theorem near_symm {i j : I} (e : Near i j) : Near j i := Or.symm e

@[simp] theorem near_add (i j k : I) : Near (i+k) (j+k) ↔ Near i j := by
  simp [Near,add_right_comm _ k (1 : I)]

@[simp] theorem near_sub (i j k : I) : Near (i-k) (j-k) ↔ Near i j := by
  simp only [sub_eq_add_neg,near_add]

instance : Alphabet (Slot I E) where
  bar a := ⟨a.pos,bar a.move⟩
  inv_inv a := by simp
  ne a e := Alphabet.ne _ (congrArg Slot.move e)
  independent a b := a.pos ≠ b.pos ∧ (Near a.pos b.pos → independent a.move b.move)
  irrefl a h := h.1 rfl
  symm h := ⟨h.1.symm,fun e => Alphabet.symm (h.2 (near_symm e))⟩
  inv := by intros; simp

variable {a b : Slot I E}

theorem sep_slots : independent a b ↔
    a.pos ≠ b.pos ∧ (Near a.pos b.pos → independent a.move b.move) := Iff.rfl

@[simp] theorem slot_bar_move (a : Slot I E) : (bar a).move = bar a.move := rfl
@[simp] theorem slot_bar_pos (a : Slot I E) : (bar a).pos = a.pos := rfl

def rot (k : I) : Rotation (Slot I E) where
  f a := ⟨a.pos + k,a.move⟩
  inj := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    simp [Slot.mk.injEq]
  inv _ := rfl
  ind := by simp [sep_slots]
  reflect := by simp [sep_slots]

theorem rot_onto (k : I) :
    Function.Surjective (rot (E := E) k).f := by
  intro a
  exact ⟨⟨a.pos-k,a.move⟩,by simp [rot]⟩

theorem no_flip (k : I) : NoFlip (rot (E := E) k) := by
  intro a n
  have h : ((rot k).f^[n] a).move = a.move := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih
  intro e
  rw [e,slot_bar_move] at h
  exact Alphabet.ne _ h

abbrev B (I : Type) [AddCommGroup I] [One I] {V : Type} (E : Network V) := G (Slot I E)

def spin (k : I) : B I E →* B I E := (rot k).hom

@[simp] theorem spin_gen (k : I) (a : Slot I E) :
    spin k (gen a) = gen (⟨a.pos+k,a.move⟩ : Slot I E) := (rot k).gen_hom a

@[simp] theorem spin_zero (g : B I E) : spin 0 g = g := by
  have h : spin (0 : I) = MonoidHom.id (B I E) := by
    apply hom_ext
    intro a
    simp
  rw [h]; rfl

theorem spin_add (k l : I) (g : B I E) : spin (k+l) g = spin k (spin l g) := by
  have h : spin (k+l) = (spin (E := E) k).comp (spin l) := by
    apply hom_ext
    intro a
    simp [add_assoc,add_comm k l]
  rw [h]; rfl

@[simp] theorem spin_len (k : I) (g : B I E) : len (spin k g) = len g :=
  (rot k).length_eq g

theorem spin_iter (k : I) (n : ℕ) (g : B I E) : (spin k)^[n] g = spin (n • k) g := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,succ_nsmul',spin_add]

def roll (k : I) (x : I → V) (i : I) := x (i-k)

omit [One I] in
@[simp] theorem roll_zero (x : I → V) : roll 0 x = x := by ext; simp [roll]

omit [One I] in
theorem roll_add (k l : I) (x : I → V) : roll (k+l) x = roll k (roll l x) := by
  ext
  simp [roll,sub_add_eq_sub_sub]

def Valid (x : I → V) := ∀ i j, Near i j → x i ≠ x j

variable {x y z : I → V}

structure Act (a : Slot I E) (x y : I → V) : Prop where
  initial : x a.pos = a.move.src
  final : y a.pos = a.move.dst
  fixed : ∀ i, i ≠ a.pos → y i = x i
  ok : Valid x
  ok' : Valid y

theorem Act.rev (h : Act a x y) : Act (bar a) y x :=
  ⟨h.final,h.initial,fun i e => (h.fixed i e).symm,h.ok',h.ok⟩

theorem Act.det (h : Act a x y) (k : Act a x z) : y = z := by
  ext i
  by_cases e : i = a.pos
  · subst i; exact h.final.trans k.final.symm
  exact (h.fixed i e).trans (k.fixed i e).symm

theorem act_square (l : independent a b) (h : Act a x y) (k : Act b y z) :
    ∃ t, Act b x t ∧ Act a t z := by
  classical
  let t := fun i => if i = b.pos then b.move.dst else x i
  have ht : Valid t := by
    have hb (j : I) (e : j ≠ b.pos) (n : Near b.pos j) : b.move.dst ≠ x j := by
      by_cases eq : j = a.pos
      · subst j
        rw [h.initial]
        exact fun ee => sep (l.2 (near_symm n)) a.move.left (.inr ee.symm)
      rw [← h.fixed _ eq,← k.fixed _ e,← k.final]
      exact k.ok' _ _ n
    intro i j e
    by_cases hi : i = b.pos
    · subst i
      have hj : j ≠ b.pos := by
        rintro rfl; exact h.ok _ _ e rfl
      simpa only [t,if_pos rfl,if_neg hj] using hb _ hj e
    by_cases hj : j = b.pos
    · subst j
      simpa only [t,if_pos rfl,if_neg hi] using (hb _ hi (near_symm e)).symm
    simpa only [t,if_neg hj,if_neg hi] using h.ok _ _ e
  refine ⟨t,⟨(h.fixed _ l.1.symm).symm.trans k.initial,if_pos rfl,
    fun _ e => if_neg e,h.ok,ht⟩,⟨?_,(k.fixed _ l.1).trans h.final,?_,ht,k.ok'⟩⟩
  · simpa only [t,if_neg l.1] using h.initial
  intro i hi
  by_cases e : i = b.pos
  · subst i; simpa only [t,if_pos rfl] using k.final
  simp only [t,if_neg e,k.fixed _ e,h.fixed _ hi]

def motion (I : Type) [AddCommGroup I] [One I] (E : Network V) : Motion (Slot I E) (I → V) where
  step := Act
  rev := Act.rev
  det := Act.det
  square := act_square

theorem Valid.roll_valid (h : Valid x) (k : I) : Valid (roll k x) :=
  fun i j e => h _ _ ((near_sub i j k).mpr e)

theorem covers_rot (k : I) : (rot k).Covers (motion I E) (roll k) := by
  intro a x y h
  change Act _ _ _ at h
  change Act ⟨a.pos+k,a.move⟩ (roll k x) (roll k y)
  refine ⟨?_,?_,?_,h.ok.roll_valid _,h.ok'.roll_valid _⟩
  · simpa [roll] using h.initial
  · simpa [roll] using h.final
  intro i e
  exact h.fixed _ (fun eq => e (sub_eq_iff_eq_add.mp eq))

theorem roll_legal (k : I) {g : B I E} (h : Legal (motion I E) g x y) :
    Legal (motion I E) (spin k g) (roll k x) (roll k y) := (rot k).legal (covers_rot k) h

theorem end_valid {g : B I E} (h : Legal (motion I E) g x y) (hx : Valid x) : Valid y := by
  change Run _ (rep g) x y at h
  generalize rep g = u at h
  induction u generalizing x with
  | nil => rwa [← run_nil.mp h]
  | cons a u ih =>
    obtain ⟨_,e,k⟩ := run_cons.mp h
    exact ih (Act.ok' e) k

theorem near3 {i j : J} (h : i ≠ j) : Near i j := by
  unfold Near
  revert i j; decide

theorem prev3 (i : J) : i - 1 = (prev i : J) := by
  have e : ∀ i : Fin 3, (i : J)-1 = (prev i : J) := by decide
  exact e i

def erase (E : Network V) : Relabel (Slot J E) (Edge E) where
  f := Slot.move
  inv _ := rfl
  ind h := h.2 (near3 h.1)

theorem erase_spin (g : B J E) (k : J) : (erase E).hom (spin k g) = (erase E).hom g := by
  obtain ⟨u,rfl⟩ := exists_word g
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [word_cons,map_mul,map_mul,map_mul,ih,spin_gen,Relabel.gen_hom,Relabel.gen_hom]
    rfl

def lane (N : ℕ) : RingSite N →+* J :=
  ZMod.castHom (by exact dvd_mul_right 3 N) _

def pick (i : J) (k : Fin N) : RingSite N := ((i.val + 3*k.val : ℕ) : RingSite N)

omit [NeZero N] in
@[simp] theorem lane_pick (i : J) (k : Fin N) : lane N (pick i k) = i := by
  unfold pick
  rw [map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
    show ((3 : ℕ) : J) = 0 from ZMod.natCast_self _,zero_mul,add_zero]

omit [NeZero N] in
theorem val_pick (i : J) (k : Fin N) : (pick i k).val = i.val + 3*k.val := by
  apply ZMod.val_natCast_of_lt
  have := ZMod.val_lt i
  omega

omit [NeZero N] in
theorem pick_inj (i : J) : Function.Injective (pick (N := N) i) := by
  intro k l e
  have h := congrArg ZMod.val e
  rw [val_pick,val_pick] at h
  exact Fin.ext (by omega)

theorem repr_site (t : RingSite N) : ∃ k : Fin N, pick (lane N t) k = t := by
  have he : lane N t = (t.val : J) := by rw [← map_natCast (lane N),ZMod.natCast_zmod_val]
  have h := ZMod.val_lt t
  refine ⟨⟨t.val/3,by omega⟩,?_⟩
  apply ZMod.val_injective
  rw [val_pick,he,ZMod.val_natCast]
  dsimp
  omega

theorem lane_eq {s t : RingSite N} (e : lane N s = lane N t) :
    ∃ k : ℕ, s + k • (3 : RingSite N) = t := by
  obtain ⟨k,hk⟩ := repr_site (t-s)
  rw [map_sub,e,sub_self] at hk
  refine ⟨k.val,?_⟩
  rw [nsmul_eq_mul,mul_comm _ (3 : RingSite N)]
  unfold pick at hk
  rw [ZMod.val_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat] at hk
  rw [hk,add_sub_cancel]

omit [NeZero N] in
theorem site_period : N • (3 : RingSite N) = 0 := by
  rw [nsmul_eq_mul,mul_comm]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (3*N)

omit [NeZero N] in
theorem lane_near {s t : RingSite N} (h : Near s t) : Near (lane N s) (lane N t) := by
  rcases h with rfl|rfl <;> simp [Near]

omit [NeZero N] in
theorem lane_near_lift (s : RingSite N) (i : J) (h : Near (lane N s) i) :
    ∃ t, lane N t = i ∧ Near s t := by
  rcases h with h|h
  · exact ⟨s-1,by rw [map_sub,map_one,h,add_sub_cancel_right],.inl (sub_add_cancel _ _).symm⟩
  exact ⟨s+1,by rw [map_add,map_one,h],.inr rfl⟩

section
variable {a : Slot J E} {b : Slot (RingSite N) E}

def proj (b : Slot (RingSite N) E) : Slot J E := ⟨lane N b.pos,b.move⟩

def bundle (N : ℕ) (a : Slot J E) : List (Slot (RingSite N) E) :=
  List.ofFn (fun k : Fin N => ⟨pick a.pos k,a.move⟩)

theorem in_bundle : b ∈ bundle N a ↔ proj b = a := by
  rw [bundle,List.mem_ofFn]
  constructor
  · rintro ⟨k,rfl⟩
    simp [proj]
  intro h
  obtain ⟨k,hk⟩ := repr_site b.pos
  subst a
  exact ⟨k,by simp [proj,hk]⟩

theorem near3_ne (i : J) : ¬Near i i := by
  simp [Near]

def expand (E : Network V) (N : ℕ) [NeZero N] :
    Expansion (Slot J E) (Slot (RingSite N) E) N where
  proj := proj
  fiber := bundle N
  size a := List.length_ofFn
  nd a := List.nodup_ofFn.mpr fun _ _ e => pick_inj a.pos (congrArg Slot.pos e)
  mem := in_bundle
  flip _ := rfl
  same := by
    intro a b e ne
    have he : lane N a.pos = lane N b.pos := congrArg Slot.pos e
    refine ⟨fun k => ne (Slot.ext k (congrArg (Slot.move (I := J)) e)),?_⟩
    intro h
    have hm := lane_near h
    rw [he] at hm
    exact (near3_ne _ hm).elim
  lift_ind := by
    intro a b h
    exact ⟨fun he => h.1 (congrArg (lane N) he),fun n => h.2 (lane_near n)⟩
  detect := by
    intro b a h
    have aux (t : RingSite N) (he : lane N t = a.pos) :
        independent b (⟨t,a.move⟩ : Slot (RingSite N) E) :=
      h _ (in_bundle.mpr (Slot.ext he rfl))
    refine ⟨fun e => (aux _ e).1 rfl,?_⟩
    intro hn
    obtain ⟨t,he,n⟩ := lane_near_lift _ _ hn
    exact (aux _ he).2 n

theorem orbit (E : Network V) (N : ℕ) [NeZero N] :
    (expand E N).Orbit (rot 3) := by
  refine ⟨rot_onto _,?_,?_⟩
  · intro b
    change proj ⟨b.pos+3,b.move⟩ = proj b
    apply Slot.ext
    · change lane N (b.pos + 3) = lane N b.pos
      rw [map_add,map_ofNat,show (3:J) = 0 by decide,add_zero]
    rfl
  intro b c e
  obtain ⟨k,hk⟩ := lane_eq (N := N) (s := b.pos) (t := c.pos) (congrArg Slot.pos e)
  have l (n : ℕ) : (rot (3 : RingSite N)).f^[n] b = ⟨b.pos + n • (3 : RingSite N),b.move⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,succ_nsmul]
      simp [rot,add_assoc]
  exact ⟨k,by rw [l,hk]; exact Slot.ext rfl (congrArg (Slot.move (I := J)) e)⟩

theorem spin_expand (k : RingSite N) (g : B J E) :
    spin k ((expand E N).hom g) = (expand E N).hom (spin (lane N k) g) := by
  apply (expand E N).equivariant (T := rot k) (S := rot (lane N k)) (rot_onto k)
  intro b
  exact Slot.ext (map_add (lane N) b.pos k) rfl

end

omit [NeZero N] in
theorem spin_three_period (g : B (RingSite N) E) : (spin (3 : RingSite N))^[N] g = g := by
  rw [spin_iter,site_period,spin_zero]

def repeatFrame (N : ℕ) (x : Frame V) (t : RingSite N) : V := x (lane N t)

theorem lane_onto (N : ℕ) [NeZero N] : Function.Surjective (lane N) :=
  fun i => ⟨pick i (0 : Fin N),lane_pick i _⟩

theorem repeat_inj : Function.Injective (repeatFrame (V := V) N) := by
  intro x y e
  ext i
  obtain ⟨t,ht⟩ := lane_onto N i
  exact ht ▸ congrFun e t

omit [NeZero N] in
theorem repeat_roll (x : Frame V) : roll 1 (repeatFrame N x) = repeatFrame N (turn x) := by
  ext t
  change x (lane N (t-1)) = x (prev (lane N t))
  rw [map_sub,map_one,prev3]

theorem repeat_of_fixed {x : RingSite N → V} (v : Valid x) (h : x = roll 3 x) :
    ∃ y : Frame V, x = repeatFrame N y := by
  have step (s : RingSite N) : x (s+3) = x s := by
    simpa [roll] using congrFun h (s+3)
  have constant {s t : RingSite N} (he : lane N s = lane N t) : x s = x t := by
    obtain ⟨k,hk⟩ := lane_eq he
    rw [← hk]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,← add_assoc,step,← ih]
  let f (i : J) := x (pick i (0 : Fin N))
  have eq (t : RingSite N) : f (lane N t) = x t := constant (lane_pick _ _)
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    obtain ⟨s,hs⟩ := lane_onto N i
    obtain ⟨t,ht,l⟩ := lane_near_lift s j (by rw [hs]; exact near3 ne)
    apply v _ _ l
    rw [← eq s,← eq t,hs,ht,e]
  exact ⟨⟨f,inj⟩,funext fun t => (eq t).symm⟩

theorem unchanged {u : List (Slot I E)} (p : Run (motion I E) u x y) {i : I}
    (h : ∀ b ∈ u, i ≠ b.pos) : y i = x i := by
  induction u generalizing x with
  | nil => rw [run_nil.mp p]
  | cons a u ih =>
    obtain ⟨s,e,k⟩ := run_cons.mp p
    exact (ih k (fun b hb => h _ (List.mem_cons_of_mem _ hb))).trans (Act.fixed e _ (h a (by simp)))

theorem once {u : List (Slot I E)} (p : Run (motion I E) u x y)
    (nd : (u.map Slot.pos).Nodup) (ha : a ∈ u) :
    x a.pos = a.move.src ∧ y a.pos = a.move.dst := by
  induction u generalizing x with
  | nil => contradiction
  | cons b u ih =>
    obtain ⟨s,e,k⟩ := run_cons.mp p
    rw [List.map_cons,List.nodup_cons] at nd
    have h (c : Slot I E) (hc : c ∈ u) : b.pos ≠ c.pos :=
      fun l => nd.1 (List.mem_map.mpr ⟨c,hc,l.symm⟩)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨Act.initial e,(unchanged k h).trans (Act.final e)⟩
    obtain ⟨l,r⟩ := ih k nd.2 ha
    exact ⟨(Act.fixed e _ (h a ha).symm).symm.trans l,r⟩

omit [NeZero N] in
theorem valid_repeat (x : Frame V) : Valid (repeatFrame N x) := by
  intro i j h e
  have l := x.injective e
  have hh := lane_near h
  change lane N i = lane N j at l
  rw [l] at hh
  exact near3_ne _ hh

theorem run_bundle {x : Frame V} {y : RingSite N → V} {a : Slot J E}
    (p : Run (motion (RingSite N) E) (bundle N a) (repeatFrame N x) y) :
    ∃ z : Frame V, Step a.move x z ∧ y = repeatFrame N z := by
  have hv := end_valid p.legal (valid_repeat x)
  have eh : roll 3 (repeatFrame N x) = repeatFrame N x := by
    ext t
    simp [roll,repeatFrame,map_ofNat,show (3:J) = 0 by decide]
  have ef : spin (3 : RingSite N) (word (bundle N a)) = word (bundle N a) := by
    have l := (orbit E N).fixed (gen a)
    rw [Expansion.hom_gen] at l
    exact l
  have hq := roll_legal 3 p.legal
  rw [ef,eh] at hq
  obtain ⟨z,hz⟩ := repeat_of_fixed hv (p.legal.det hq)
  subst y
  obtain ⟨t,ht⟩ := lane_onto N a.pos
  have nd : ((bundle N a).map Slot.pos).Nodup := by
    simp only [bundle,List.map_ofFn,List.nodup_ofFn]
    exact pick_inj a.pos
  have h := once p nd (a := ⟨t,a.move⟩) (in_bundle.mpr (Slot.ext ht rfl))
  change x (lane N t) = a.move.src ∧ z (lane N t) = a.move.dst at h
  rw [ht] at h
  refine ⟨z,⟨a.pos,h.1,h.2,?_⟩,rfl⟩
  intro j hj
  obtain ⟨s,hs⟩ := lane_onto N j
  have e : z (lane N s) = x (lane N s) := by
    apply unchanged p
    intro b hb k
    have f : lane N b.pos = a.pos := congrArg Slot.pos (in_bundle.mp hb)
    exact hj (hs.symm.trans ((congrArg (lane N) k).trans f))
  rw [hs] at e
  exact e

theorem collapse_run {x y : Frame V} {u : List (Slot J E)}
    (p : Run (motion (RingSite N) E) (u.flatMap (bundle N)) (repeatFrame N x) (repeatFrame N y)) :
    Run (tokens E) (u.map (erase E).f) x y := by
  induction u generalizing x with
  | nil => exact repeat_inj (run_nil.mp p)
  | cons a u ih =>
    rw [List.flatMap_cons,run_append] at p
    obtain ⟨s,e,k⟩ := p
    obtain ⟨z,hz,rfl⟩ := run_bundle e
    exact run_cons.mpr ⟨z,hz,ih k⟩

theorem collapse {x y : Frame V} {g : B J E}
    (p : Legal (motion (RingSite N) E) ((expand E N).hom g) (repeatFrame N x) (repeatFrame N y)) :
    Legal (tokens E) ((erase E).hom g) x y := by
  have r := (expand E N).red (rep_red g)
  have q := p.run (( (expand E N).hom_word (rep g)).symm.trans
    (congrArg _ (word_rep g))) r
  have he := (collapse_run q).legal
  rw [← Relabel.map_word,word_rep] at he
  exact he

end

end Sites
end OrientedLatticeShift
