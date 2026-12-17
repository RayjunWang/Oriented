import OrientedShift.Shuffle
import OrientedShift.Reduction
import OrientedShift.Six

/-! Deletion of an unused color and reversal of all arcs. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Certificate

open Check

def drop (v i : Fin 7) : Fin 6 :=
  ⟨if i.val < v.val then i.val else i.val - 1, by split <;> omega⟩

theorem drop_inj {v i j : Fin 7} (hi : i ≠ v) (hj : j ≠ v) (e : drop v i = drop v j) :
    i = j := by
  have h := congrArg Fin.val e
  simp only [drop] at h
  split_ifs at h <;> omega

theorem unused {A : ℕ} (v : Fin 7)
    (h : (∀ i, ¬ arc 7 A v i) ∨ (∀ i, ¬ arc 7 A i v)) : No 3 7 A := by
  rintro R ho he ⟨c,hc,hc'⟩
  have skip (x : FreePart 3) : c x ≠ v := by
    intro eq
    rcases h with h|h
    · exact h _ (eq ▸ he _ _ (hc' x _ ⟨0,rfl⟩))
    have e : Arc (translate (-basis 0) x) x := by
      refine ⟨0,Subtype.ext ?_⟩
      funext g
      simp [translate,shift]
    exact h _ (eq ▸ he _ _ (hc' _ _ e))
  let Q (a b : Fin 6) := ∃ i j, i ≠ v ∧ j ≠ v ∧ R i j ∧ drop v i = a ∧ drop v j = b
  have ok : Oriented Q := by
    constructor
    · rintro _ ⟨i,j,hi,hj,e,rfl,q⟩
      obtain rfl := drop_inj hj hi q
      exact ho.1 _ e
    rintro _ _ ⟨i,j,hi,hj,e,rfl,rfl⟩ ⟨p,q,hp,hq,l,u,w⟩
    obtain rfl := drop_inj hp hj u
    obtain rfl := drop_inj hq hi w
    exact ho.2 _ _ e l
  have six : HasContinuous 3 6 :=
    ⟨Q,ok,drop v ∘ c,(continuous_of_discreteTopology (f := drop v)).comp hc,
      fun x y e => ⟨_,_,skip x,skip y,hc' _ _ e,rfl,rfl⟩⟩
  have := plane_lower 6 (restrict_continuous (by decide) six)
  omega

def reflect {d : ℕ} (x : FreePart d) : FreePart d :=
  ⟨fun u => x.val (-u),by
    intro g e
    have h : -g = 0 := by
      apply x.property
      funext v
      have l := congrFun e (-v)
      change x.val (-(-v + g)) = x.val (- -v) at l
      simpa [shift,add_comm] using l
    simpa using h⟩

theorem flip {d k : ℕ} {R : Fin k → Fin k → Prop} (hc : ContinuousTo d R) :
    ContinuousTo d (fun i j => R j i) := by
  obtain ⟨c,hc,h⟩ := hc
  have hr : Continuous (reflect (d := d)) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    exact (continuous_apply (-v)).comp continuous_subtype_val
  refine ⟨c ∘ reflect,hc.comp hr,?_⟩
  rintro x y ⟨i,rfl⟩
  apply h
  refine ⟨i,Subtype.ext ?_⟩
  funext v
  simp [translate,reflect,shift,neg_add_rev,add_comm]

variable {A B C x y p : ℕ}

theorem half (ht : testPart A x y B p) (h : No 3 7 B)
    {R : Fin 7 → Fin 7 → Prop} (ho : Oriented R) (hi : ∀ a b, R a b → arc 7 A a b)
    (hne : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)) : ¬ContinuousTo 3 R := by
  rintro ⟨c,hc,he⟩
  let f := label p
  have inj : Function.Injective f := inject_label ht
  have landed (a b : Fin 7) (r : R a b) :
      if turnTarget p then arc 7 B (f b) (f a) else arc 7 B (f a) (f b) :=
    test_sound ht a b (hi a b r) (hne a b r)
  let T (i j : Fin 7) := ∃ a b, R a b ∧ f a = i ∧ f b = j
  have ot : Oriented T := by
    constructor
    · rintro _ ⟨a,b,h,rfl,e⟩
      exact ho.1 _ ((inj e) ▸ h)
    rintro _ _ ⟨a,b,h,rfl,rfl⟩ ⟨s,t,l,e,e'⟩
    obtain rfl := inj e
    obtain rfl := inj e'
    exact ho.2 _ _ h l
  have ct : ContinuousTo 3 T :=
    ⟨f ∘ c,(continuous_of_discreteTopology (f := f)).comp hc,
      fun u v huv => ⟨_,_,he u v huv,rfl,rfl⟩⟩
  by_cases e : turnTarget p = true
  · apply h (fun i j => T j i) ⟨ot.1,fun a b => ot.2 b a⟩ _ (flip ct)
    rintro _ _ ⟨a,b,r,rfl,rfl⟩
    simpa only [e,if_true] using landed a b r
  apply h T ot _ ct
  rintro _ _ ⟨a,b,r,rfl,rfl⟩
  simpa only [if_neg e] using landed a b r

theorem fork (x y p q : ℕ) (hb : No 3 7 B) (hc : No 3 7 C)
    (hs : testPart A x y B p && testPart A y x C q) : No 3 7 A := by
  intro R ho hi
  by_cases he : ∀ a b, R a b → ¬(a.val = x ∧ b.val = y)
  · exact half (split_ok hs).1 hb ho hi he
  push Not at he
  obtain ⟨a,b,h,rfl,rfl⟩ := he
  apply half (split_ok hs).2 hc ho hi
  rintro s t e ⟨es,et⟩
  obtain rfl := Fin.ext es
  obtain rfl := Fin.ext et
  exact ho.2 _ _ h e

end Certificate
end OrientedLatticeShift
