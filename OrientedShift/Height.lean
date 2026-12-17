import OrientedShift.Verify

/-! Truncated distance and parent tables certify that short token loops
cannot occur. No connectedness of the graph is required. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Certificate

open Trace Tokens Sites Faces

def datum (n table r x : ℕ) := table >>> (9*(n*r+x))

def depth (n table r x : ℕ) := datum n table r x &&& 7

def parent (n table r x : ℕ) := (datum n table r x >>> 3) &&& 63

def depthStep (n table x y r : ℕ) : Bool :=
  let d := depth n table r
  d y ≤ d x + 1 &&
    (d x > 3 || d x < d y || (d y < d x && parent n table r x == y))

def heightTest (n M table : ℕ) : Bool :=
  below (fun x => depth n table x x == 0 &&
    below (fun y => guard (edgeBit n M x y) (below (depthStep n table x y) n)) n) n

variable {n M table r : ℕ}

theorem inside (hn : 0 < n) (e : Edge (graph n M)) : e.src < n ∧ e.dst < n := by
  have h : edgeBit n M e.src e.dst := e.link
  simp only [edgeBit,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h
  exact (h.2.resolve_left hn.ne').1.1

theorem depth_step (hn : 0 < n) (test : heightTest n M table) (hr : r < n)
    (e : Edge (graph n M)) :
    depth n table r e.dst ≤ depth n table r e.src + 1 ∧
      (depth n table r e.src > 3 ∨ depth n table r e.src < depth n table r e.dst ∨
        depth n table r e.dst < depth n table r e.src ∧ parent n table r e.src = e.dst) := by
  obtain ⟨h₁,h₂⟩ := inside hn e
  have q := (split_ok (below_ok test h₁)).2
  have k := guarded (below_ok q h₂) (show edgeBit _ _ _ _ from e.link)
  have l := below_ok k hr
  simpa only [depthStep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    or_assoc] using l

theorem height_valid (hn : 0 < n) (test : heightTest n M table) : Sparse (graph n M) := by
  intro r
  by_cases hr : r < n
  · have f := depth_step hn test hr
    have l (e : Edge (graph n M)) (h : depth n table r e.src ≤ 3)
        (k : depth n table r e.dst < depth n table r e.src) :
        parent n table r e.src = e.dst :=
      ((f e).2.resolve_left (not_lt.mpr h)).resolve_left (not_lt.mpr k.le) |>.2
    refine ⟨depth n table r,⟨beq_iff_eq.mp (split_ok (below_ok test hr)).1,
      fun e => (f e).1,?_,?_⟩⟩
    · intro e he
      have := (f e).2; omega
    intro e g eq he le lg
    apply Edge.ext eq
    rw [← l e he le,← l g (eq ▸ he) lg,eq]
  let d (i : ℕ) := if i = r then 0 else 4
  have f (e : Edge (graph n M)) : d e.src = 4 ∧ d e.dst = 4 := by
    obtain ⟨a,b⟩ := inside hn e
    dsimp only [d]
    split_ifs <;> omega
  refine ⟨d,⟨by simp [d],?_,?_,?_⟩⟩
  · intro e; rw [(f e).1,(f e).2]; decide
  · intro e h; rw [(f e).1] at h; contradiction
  intro e g _ h; rw [(f e).1] at h; contradiction

theorem fromTwo {A : ℕ} (m s T : ℕ)
    (test : testSmall A 0 0 2 6 m s T && testHex A 6 m s T) :
    Check.No 3 7 A := exclude_routes 0 0 2 6 m s T test no_two

theorem fromSeven {A : ℕ} (n M m s T table : ℕ)
    (test : testSmall A n M 7 36 m s T && testHex A 36 m s T)
    (ht : (0 < n) && heightTest n M table) :
    Check.No 3 7 A :=
  exclude_routes n M 7 36 m s T test
    (height_valid (of_decide_eq_true (split_ok ht).1) (split_ok ht).2).no_seven

end Certificate
end OrientedLatticeShift
