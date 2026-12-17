import OrientedShift.Decode

/-! The checks quantify over all possible endpoints. The order on the
seven colors only removes repetitions justified in Faces. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Certificate
open Trace Tokens Sites Faces

def guard (p v : Bool) := if p then v else true

def testSmall (A n M D W m s T : ℕ) : Bool :=
  let r := arcBit 7 A
  let p := route W m s T
  each fun a => !(r a a) &&
    each fun b => guard (r a b) <|
    each fun c => guard (b < c && r a c) <|
    each fun e => guard (r b e && r c e) <|
      routeOK n M D a b c e (p a b c e) &&
      (each fun d => guard (c < d && r a d && r d e) <|
        triangleTest (p a b c e) (p a c d e) (p a b d e)) &&
      (each fun f => guard (e < f && r b f && r c f) <|
        each fun h => guard (r e h && r f h) <|
          squareTest (p a b c e) (p c e f h) (p b e f h) (p a b c f))

def testHex (A W m s T : ℕ) : Bool :=
  let r := arcBit 7 A
  let p := route W m s T
  each fun a => each fun b => guard (r a b) <|
    each fun c => guard (b != c && r a c) <|
    each fun e => guard (r b e && r c e) <|
    each fun d => guard (r a d && !(r d e)) <|
    each fun f => guard (r b f && r d f && !(r c f)) <|
    each fun g => guard (r c g && r d g && !(r b g)) <|
    each fun h => guard (r e h && r f h && r g h) <|
      hexTest (p a b c e) (p c e g h) (p a c d g)
        (p d g f h) (p a d b f) (p b f e h)

theorem guarded {p v : Bool} (h : guard p v) (e : p) : v := by simpa [guard,e] using h

theorem both {p v : Bool} (e : p) (f : v) : (p && v) = true := by simp [e,f]

theorem split_ok {p v : Bool} (h : p && v) : p = true ∧ v = true := by simpa using h

theorem negated {p : Bool} (h : ¬p = true) : (!p) = true := by cases p <;> simp_all

theorem decide_lt {i j : Fin 7} (h : i < j) : decide (i.val < j.val) = true :=
  decide_eq_true (show i.val < j.val from h)

variable {A n M D W m s T : ℕ} {a b c d e f g h : Fin 7}

theorem yes (a b : Fin 7) (e : Check.arc 7 A a b) : arcBit 7 A a b :=
  beq_iff_eq.mpr e

theorem no (a b : Fin 7) (e : ¬ Check.arc 7 A a b) : (!(arcBit 7 A a b)) = true :=
  negated (fun h => e (beq_iff_eq.mp h))

def data (n M D W m s T : ℕ) (a b c e : Fin 7) : Bool :=
  let p := route W m s T
  routeOK n M D a b c e (p a b c e)

theorem nodiag (test : testSmall A n M D W m s T) : ∀ a : Fin 7, ¬Check.arc 7 A a a := by
  intro a h
  dsimp only [testSmall] at test
  have t := (split_ok (each_ok test a)).1
  simp [yes _ _ h] at t

theorem ordered_data (test : testSmall A n M D W m s T)
    (r : Diamond (Check.arc 7 A) a b c e) (l : b < c) :
    data n M D W m s T a b c e := by
  obtain ⟨ab,be,ac,ce⟩ := r
  dsimp only [testSmall] at test
  have t := (split_ok (each_ok test a)).2
  have t := guarded (each_ok t b) (yes _ _ ab)
  have t := guarded (each_ok t c) (both (decide_lt l) (yes _ _ ac))
  have t := guarded (each_ok t e) (both (yes _ _ be) (yes _ _ ce))
  exact (split_ok (split_ok t).1).1

theorem all_data (test : testSmall A n M D W m s T)
    (r : Diamond (Check.arc 7 A) a b c e) :
    SafePath (graph n M) D a b c e (plan n M W m s T a b c e) := by
  rcases lt_trichotomy b c with l|rfl|l
  · have h := ordered_data test r l
    unfold data at h
    exact check_route h
  · simp [SafePath,plan,route]
  have rr : Diamond (Check.arc 7 A) a c b e := ⟨r.2.2.1,r.2.2.2,r.1,r.2.1⟩
  have h := ordered_data test rr l
  unfold data at h
  have q := (check_route h).rev
  unfold plan
  rw [route_rev W m s T a c b,lift_rev]
  exact q

theorem check_faces (test : testSmall A n M D W m s T) (hex : testHex A W m s T) :
    Ordered (Check.arc 7 A) (plan n M W m s T) where
  refl := by intro a b c; simp [plan,route]
  rev := by intro a b c d; unfold plan; rw [route_rev W m s T a b c,lift_rev]
  tri := by
    intro a b c d e h l k
    obtain ⟨ab,ac,ad,be,ce,de⟩ := h
    dsimp only [testSmall] at test
    have t := (split_ok (each_ok test a)).2
    have t := guarded (each_ok t b) (yes _ _ ab)
    have t := guarded (each_ok t c) (both (decide_lt l) (yes _ _ ac))
    have t := guarded (each_ok t e) (both (yes _ _ be) (yes _ _ ce))
    have t := (split_ok (split_ok t).1).2
    have t := guarded (each_ok t d) (both (both (decide_lt k) (yes _ _ ad)) (yes _ _ de))
    exact triangle_ok _ t
  square := by
    intro a b c e f h r l k
    obtain ⟨ab,ac,be,ce,bf,cf,eh,fh⟩ := r
    dsimp only [testSmall] at test
    have t := (split_ok (each_ok test a)).2
    have t := guarded (each_ok t b) (yes _ _ ab)
    have t := guarded (each_ok t c) (both (decide_lt l) (yes _ _ ac))
    have t := guarded (each_ok t e) (both (yes _ _ be) (yes _ _ ce))
    have t := (split_ok t).2
    have t := guarded (each_ok t f) (both (both (decide_lt k) (yes _ _ bf)) (yes _ _ cf))
    have t := guarded (each_ok t h) (both (yes _ _ eh) (yes _ _ fh))
    exact square_ok _ t
  hollow := by
    intro a b c d e f g h r bg cf de
    obtain ⟨ab,ac,ad,be,ce,bf,df,cg,dg,eh,fh,gh⟩ := r
    have bc : (b.val != c.val) = true :=
      bne_iff_ne.mpr (fun eq => bg ((Fin.ext eq : b = c).symm ▸ cg))
    dsimp only [testHex] at hex
    have t := guarded (each_ok (each_ok hex a) b) (yes _ _ ab)
    have t := guarded (each_ok t c) (both bc (yes _ _ ac))
    have t := guarded (each_ok t e) (both (yes _ _ be) (yes _ _ ce))
    have t := guarded (each_ok t d) (both (yes _ _ ad) (no _ _ de))
    have t := guarded (each_ok t f) (both (both (yes _ _ bf) (yes _ _ df)) (no _ _ cf))
    have t := guarded (each_ok t g) (both (both (yes _ _ cg) (yes _ _ dg)) (no _ _ bg))
    have t := guarded (each_ok t h) (both (both (yes _ _ eh) (yes _ _ fh)) (yes _ _ gh))
    exact hex_ok _ t

theorem exclude_routes (n M D W m s T : ℕ) (h : testSmall A n M D W m s T && testHex A W m s T)
    (hn : ¬Short (graph n M) D) : Check.No 3 7 A := by
  obtain ⟨t,x⟩ := split_ok h
  apply Check.exact_no
  intro hc
  let a : Routes (Check.arc 7 A) (graph n M) D :=
    { col := Fin.val
      path := plan n M W m s T
      distinct := fun {u v} r e => nodiag t _ (by cases Fin.ext e; exact r)
      walk := fun h => (all_data t h).1
      avoids := fun h => (all_data t h).2.1
      bound := fun h => (all_data t h).2.2
      rev := (check_faces t x).laws.rev
      cube := (check_faces t x).laws.all }
  exact hn (Ribbon.short_motion a hc)

end Certificate
end OrientedLatticeShift
