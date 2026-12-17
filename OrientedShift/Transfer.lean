import OrientedShift.Coding

set_option autoImplicit false
open Set OrientedLatticeShift.Grid

namespace OrientedLatticeShift
namespace Coding

variable {d k n : ℕ}

def block (n : ℕ) (x : Config d) (g : Ball d n) : Fin 2 := x g.val

theorem block_eq {x y : Config d} :
    block n x = block n y ↔ ∀ g, δ g 0 ≤ n → x g = y g := by
  exact ⟨fun e g h => congrFun e ⟨g,h⟩,fun e => funext fun g => e g g.property⟩

theorem block_open {P : (Ball d n → Fin 2) → Prop} :
    IsOpen {x : Config d | P (block n x)} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨⋂ g : Ball d n, {y : Config d | y g.val = x g.val},?_,?_,
    mem_iInter.mpr fun _ => rfl⟩
  · intro y hy
    have e : block n y = block n x := funext fun g => mem_iInter.mp hy g
    change P (block n y)
    rw [e]
    exact hx
  · exact isOpen_iInter_of_finite fun g =>
      (isOpen_discrete {x g.val}).preimage (f := fun y : Config d => y g.val) (continuous_apply g.val)

def Decides (c : FreePart d → Fin k) (n : ℕ) (p : Ball d n → Fin 2) : Prop :=
  ∀ y z : FreePart d, block n y.val = p → block n z.val = p → c y = c z

def Good (c : FreePart d → Fin k) (n : ℕ) : Set (Config d) :=
  {x | Decides c n (block n x)}

theorem good_mono (c : FreePart d → Fin k) : Monotone (Good c) := by
  intro a b hab x hx y z hy hz
  apply hx y z
  · exact block_eq.mpr fun g h => block_eq.mp hy g (h.trans hab)
  · exact block_eq.mpr fun g h => block_eq.mp hz g (h.trans hab)

theorem good_cover {c : FreePart d → Fin k} (hc : Continuous c) (x : FreePart d) :
    ∃ n, x.val ∈ Good c n := by
  have hop : IsOpen (c ⁻¹' {c x}) := (isOpen_discrete _).preimage hc
  obtain ⟨U,ho,hu⟩ := isOpen_induced_iff.mp hop
  have hx : x.val ∈ U := by
    change x ∈ (Subtype.val ⁻¹' U : Set (FreePart d))
    rw [hu]
    exact rfl
  obtain ⟨I,A,hA,hsub⟩ := isOpen_pi_iff.mp ho _ hx
  let n := I.sup fun g => δ g 0
  have fixed (y : FreePart d) (hy : block n y.val = block n x.val) : c y = c x := by
    change y ∈ c ⁻¹' {c x}
    rw [← hu]
    apply hsub
    intro g hg
    rw [block_eq.mp hy g (Finset.le_sup (f := fun v => δ v 0) hg)]
    exact (hA g hg).2
  exact ⟨n,fun y z hy hz => (fixed _ hy).trans (fixed _ hz).symm⟩

theorem shrink {V : ℕ → Set (Config d)} (hv : ∀ n, IsClosed (V n))
    (hm : Antitone V) {U : Set (Config d)} (ho : IsOpen U)
    (hi : (⋂ n, V n) ⊆ U) : ∃ n, V n ⊆ U := by
  by_contra! h
  have hn (n) : (V n \ U).Nonempty := Set.not_subset.mp (h n)
  have hc (n) : IsClosed (V n \ U) := (hv n).sdiff ho
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => V n \ U) (fun n => sdiff_subset_sdiff (hm (Nat.le_succ n)) Subset.rfl)
      hn (hc 0).isCompact hc
  exact (mem_iInter.mp hx 0).2 (hi (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))

theorem bounded (hd : 0 < d) {c : FreePart d → Fin k} (hc : Continuous c) :
    ∃ (n : ℕ) (P : Plan d), ∀ w x, Proper P.guard w → P.Fits w x →
      x ∈ Good c n ∧ ∃ y : FreePart d, block (n+1) y.val = block (n+1) x := by
  obtain ⟨V,hv,hm,hf⟩ := exhaustion hd
  have hcl (n) := (hv n).1
  have cover : (⋂ n, V n) ⊆ ⋃ n, Good c n :=
    fun x hx => mem_iUnion.mpr (good_cover hc ⟨x,hf x hx⟩)
  obtain ⟨n,hn⟩ := (isClosed_iInter hcl).isCompact.elim_directed_cover
    (Good c) (fun _ => block_open) cover (good_mono c).directed_le
  let U := {x : Config d | ∃ y : FreePart d, block (n+1) y.val = block (n+1) x}
  have ho : IsOpen U := block_open (P := fun p => ∃ y : FreePart d, block (n+1) y.val = p)
  obtain ⟨b,hb⟩ := shrink hcl hm ((show IsOpen (Good c n) from block_open).inter ho)
    (fun x hx => ⟨hn hx, ⟨⟨x,hf x hx⟩,rfl⟩⟩)
  obtain ⟨P,hP⟩ := (hv b).2
  exact ⟨n,P,fun w x hw hx => hb (hP w x hw hx)⟩

structure Rule (d : ℕ) (R : Fin k → Fin k → Prop) where
  guard : ℕ
  radius : ℕ
  run : Raw d → Fin k
  locality : ∀ w z, Same radius w z → run w = run z
  legal : ∀ w, Proper guard w → ∀ i : Fin d, R (run w) (run (view (basis i) w))

theorem has_free (d : ℕ) : Nonempty (FreePart d) := by
  classical
  refine ⟨⟨fun t => if t = 0 then 1 else 0,?_⟩⟩
  intro g e
  by_contra h
  have a := congrFun e 0
  simp [shift,h] at a

theorem δ_step (i : Fin d) : δ (basis i) 0 ≤ 1 := by
  apply δ_le.mpr
  intro j
  by_cases h : j = i <;> simp [basis,h]

theorem tr_block {x y : Config d} (h : block (n+1) x = block (n+1) y) (i : Fin d) :
    block n (shift (basis i) x) = block n (shift (basis i) y) := by
  apply block_eq.mpr
  intro g hg
  exact block_eq.mp h _ ((δ_plus _ _).trans (Nat.add_le_add hg (δ_step i)))

/-- Finite local transfer. The input variables separate a displacement from
every one of its translates. There is no freeness restriction beyond the
finite list of inequalities required by the guard. -/
theorem transfer (hd : 0 < d) {R : Fin k → Fin k → Prop} (h : ContinuousTo d R) :
    Nonempty (Rule d R) := by
  classical
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨n,P,hP⟩ := bounded hd hc
  have select (p : Ball d (n+1) → Fin 2) :
      ∃ x : FreePart d, (∃ y : FreePart d, block (n+1) y.val = p) → block (n+1) x.val = p := by
    by_cases e : ∃ y : FreePart d, block (n+1) y.val = p
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨(has_free d).some,fun h => (e h).elim⟩
  choose read hr using select
  let code (w : Raw d) : Config d := fun g => P.bit (view g w)
  let F (w : Raw d) := read (block (n+1) (code w))
  have hfit (w : Raw d) : P.Fits w (code w) := fun _ _ => rfl
  have heq (w : Raw d) (hw : Proper P.guard w) :
      block (n+1) (F w).val = block (n+1) (code w) :=
    hr _ (hP w _ hw (hfit w)).2
  obtain ⟨b,hb⟩ := P.bLocal
  refine ⟨⟨P.guard,b+(n+1),fun w => c (F w),?_,?_⟩⟩
  · intro w z e
    have eq : block (n+1) (code w) = block (n+1) (code z) :=
      block_eq.mpr fun g hg => hb _ _ (e.at_view (g := g) (by omega))
    unfold F
    rw [eq]
  · intro w hw i
    have hh : code (view (basis i) w) = shift (basis i) (code w) := by
      funext g
      simp only [code,shift,view_add]
    have eg : c (F (view (basis i) w)) = c (translate (basis i) (F w)) := by
      apply (hP _ _ (hw.at_view (basis i)) (hfit _)).1
      · exact block_eq.mpr fun g hg => block_eq.mp (heq _ (hw.at_view _)) g (by omega)
      · rw [hh]
        exact tr_block (heq w hw) _
    rw [eg]
    exact he _ _ ⟨i,rfl⟩

end Coding
end OrientedLatticeShift
