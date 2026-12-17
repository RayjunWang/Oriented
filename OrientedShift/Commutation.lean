import OrientedShift.Motion
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Group.Commute.Basic

/-! Traces that commute with a cyclically reduced word. Projection to
dependent sets converts the question into one about ordinary strings. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Trace

noncomputable section

variable {L : Type} [Alphabet L] {a b : L} {u v w : List L} {g h : G L}

theorem keep_suffix (a : L) (r : Reduced (u++v))
    (h : ∀ b ∈ v, b ∈ u) :
    ∃ w, Reduced (w++v) ∧ word (w++v) = gen a * word (u++v) := by
  by_cases e : First (bar a) (u++v)
  · have f : First (bar a) u := by
      rcases first_append.mp e with k|⟨k,l⟩
      · exact k
      exact (Alphabet.irrefl _ (k _ (h _ l.mem))).elim
    obtain ⟨w,hw⟩ := f.expose
    have eq := hw.right v
    refine ⟨w,(red_cons.mp (eq.red.mp r)).1,?_⟩
    rw [eq.eq,List.cons_append,word_cons,gen_bar,mul_inv_cancel_left]
  exact ⟨a::u,red_cons.mpr ⟨r,e⟩,rfl⟩

theorem Cyclic.pad (h : Cyclic u) (v : List L) (m : ℕ) :
    ∃ w, Reduced (w ++ copies u m) ∧
      word (w ++ copies u m) = word v * word u ^ (v.length + m) := by
  induction v generalizing m with
  | nil => exact ⟨[],h.snoc,by simp⟩
  | cons a v ih =>
    obtain ⟨p,hp,ep⟩ := ih (m+1)
    rw [copies_succ,← List.append_assoc] at hp ep
    obtain ⟨w,hw,ew⟩ := keep_suffix a hp (fun _ hk =>
      List.mem_append.mpr (Or.inr (mem_copies.mp hk).1))
    refine ⟨w,hw,?_⟩
    rw [ew,ep,List.length_cons,word_cons,mul_assoc,show v.length+1+m = v.length+(m+1) by omega]

def TraceComm (u v : List L) : Prop := Shuffle (u++v) (v++u)

/-- After multiplication by a sufficiently large power, commutation
of group elements is already commutation without cancellation. -/
theorem Cyclic.promote (h : Cyclic u) (c : Commute (word u) g) :
    ∃ (k : ℕ) (v : List L), word v = g * word u ^ k ∧ Reduced v ∧
      (∀ a ∈ u, a ∈ v) ∧ TraceComm u v := by
  obtain ⟨w,r,e⟩ := h.pad (rep g) 1
  rw [copies_one] at r e
  rw [word_rep] at e
  have r' : Reduced ((w++u)++u) := by
    rw [reduced_join]
    refine ⟨r,h.red,?_⟩
    intro a ha hf
    rcases last_append.mp ha with l|⟨l,_⟩
    · exact (reduced_join.mp h).2.2 _ l hf
    exact hf.block (clear_bar.mpr l)
  have ec : word (u++(w++u)) = word ((w++u)++u) := by
    rw [word_append,word_append (w++u),e,← mul_assoc,c.eq,mul_assoc,
      ← pow_succ',mul_assoc,← pow_succ]
  have r'' : Reduced (u++(w++u)) := by
    apply red_of_len
    rw [ec,r'.length_eq,List.length_append,List.length_append (as := u),Nat.add_comm]
  exact ⟨_,w++u,e,r,fun _ ha => List.mem_append.mpr (.inr ha),r''.unique r' ec⟩

omit [Alphabet L] in
theorem common_root (p q : List L) (h : p++q = q++p) :
    ∃ (t : List L) (m n : ℕ), p = copies t m ∧ q = copies t n := by
  by_cases e : p = []
  · exact ⟨q,0,1,e,(copies_one q).symm⟩
  by_cases f : q = []
  · exact ⟨p,1,0,(copies_one p).symm,f⟩
  have hp := List.length_pos_iff.mpr e
  have hq := List.length_pos_iff.mpr f
  rcases List.append_eq_append_iff.mp h with ⟨r,hr,kr⟩|⟨r,hr,kr⟩
  · have hs := congrArg List.length hr
    rw [List.length_append] at hs
    obtain ⟨t,m,n,hm,hn⟩ := common_root p r (hr.symm.trans kr)
    exact ⟨t,m,m+n,hm,by rw [hr,hm,hn,copies_add]⟩
  have hs := congrArg List.length hr
  rw [List.length_append] at hs
  obtain ⟨t,m,n,hm,hn⟩ := common_root q r (hr.symm.trans kr)
  exact ⟨t,n+m,m,by rw [kr,hm,hn,copies_add],hm⟩
termination_by p.length + q.length
decreasing_by all_goals (simp_all only [List.length_append]; omega)

section Counts

omit [Alphabet L]

theorem read_copies (P : L → Prop) (w : List L) (m : ℕ) :
    read P (copies w m) = copies (read P w) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [copies_succ,read_append,ih,copies_succ]

def tally (a : L) (w : List L) := (read (· = a) w).length

@[simp] theorem tally_copies (a : L) (w : List L) (m : ℕ) :
    tally a (copies w m) = tally a w * m := by
  rw [tally,read_copies,copies_len]
  rfl

theorem tally_read {P : L → Prop} (h : P a) (w : List L) :
    tally a (read P w) = tally a w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases hb : P b
    · by_cases ha : b = a <;> simp [tally,read_cons,hb,ha,h] at ih ⊢ <;> exact ih
    have ha : b ≠ a := fun e => hb (e ▸ h)
    simp [tally,read_cons,hb,ha] at ih ⊢
    exact ih

theorem tally_pos (hs : a ∈ u) : 0 < tally a u :=
  List.length_pos_of_mem (read_mem.mpr ⟨hs,rfl⟩ : a ∈ read (· = a) u)

theorem root_equal (he : u++v = v++u) (ha : a ∈ u) {m n : ℕ}
    (ht : tally a u * m = tally a v * n) : copies u m = copies v n := by
  obtain ⟨p,r,s,hp,hq⟩ := common_root u v he
  rw [hp] at ha
  rw [hp,hq,tally_copies,tally_copies,Nat.mul_assoc,Nat.mul_assoc] at ht
  rw [hp,hq,← copies_mul,← copies_mul,Nat.eq_of_mul_eq_mul_left
    (tally_pos (mem_copies.mp ha).1) ht]

end Counts

theorem TraceComm.read_comm (h : TraceComm u v) {P : L → Prop} (hp : Test P) :
    read P u ++ read P v = read P v ++ read P u := by
  simpa only [read_append] using Shuffle.read_eq h hp

theorem TraceComm.restrict (h : TraceComm u v) (ha : a ∈ u) (hb : b ∈ v)
    (e : ¬independent a b) : b ∈ u := by
  let P := fun x => x = a ∨ x = b
  obtain ⟨p,r,s,hp,hq⟩ := common_root _ _ (h.read_comm (pair_test e))
  have hua : a ∈ read P u := read_mem.mpr ⟨ha,.inl rfl⟩
  have hvb : b ∈ read P v := read_mem.mpr ⟨hb,.inr rfl⟩
  change read P u = _ at hp
  change read P v = _ at hq
  rw [hp] at hua
  rw [hq] at hvb
  have z : b ∈ read P u := hp.symm ▸ mem_copies.mpr
    ⟨(mem_copies.mp hvb).1,(mem_copies.mp hua).2⟩
  exact (read_mem.mp z).1

theorem TraceComm.projection (h : TraceComm u v) (ha : a ∈ u) {m n : ℕ}
    (ht : tally a u * m = tally a v * n) {P : L → Prop} (hp : Test P) (e : P a) :
    copies (read P u) m = copies (read P v) n :=
  root_equal (h.read_comm hp) (read_mem.mpr ⟨ha,e⟩) (by simpa only [tally_read e] using ht)

theorem TraceComm.propagate (h : TraceComm u v) (ha : a ∈ u) (e : ¬independent a b)
    {m n : ℕ} (ht : tally a u * m = tally a v * n) :
    tally b u * m = tally b v * n := by
  have E := congrArg (tally b) (h.projection ha ht (pair_test e) (.inl rfl))
  have hb : b = a ∨ b = b := .inr rfl
  simpa only [tally_copies,tally_read (P := fun x => x = a ∨ x = b) hb] using E

def Linked (u : List L) : Prop :=
  ∀ (P : L → Prop), (∀ a ∈ u, ∀ b ∈ u, ¬independent a b → P a → P b) →
    ∀ a ∈ u, P a → ∀ b ∈ u, P b

theorem TraceComm.commensurate (h : TraceComm u v) (hc : Linked u)
    (hs : ∀ a ∈ v, a ∈ u) (hu : 0 < u.length) :
    ∃ m n : ℕ, 0 < n ∧ word u ^ m = word v ^ n := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil u (List.length_pos_iff.mp hu)
  let m := tally a v
  let n := tally a u
  have hp : ∀ b ∈ u, tally b u * m = tally b v * n :=
    hc (fun b => tally b u * m = tally b v * n)
      (fun _ h₁ _ _ hn e => h.propagate h₁ hn e) a ha (Nat.mul_comm _ _)
  refine ⟨m,n,tally_pos ha,?_⟩
  rw [← word_copies,← word_copies]
  apply Shuffle.eq
  apply Agree.shuffle
  intro P ht
  rw [read_copies,read_copies]
  by_cases e : ∃ b ∈ u, P b
  · obtain ⟨b,hb,pb⟩ := e
    exact h.projection hb (hp b hb) ht pb
  have eu : read P u = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    exact e ⟨b,read_mem.mp hb⟩
  have ev : read P v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    exact e ⟨b,hs b (read_mem.mp hb).1,(read_mem.mp hb).2⟩
  have ec (k : ℕ) : copies ([] : List L) k = [] :=
    List.length_eq_zero_iff.mp (by simp)
  rw [eu,ev,ec,ec]

theorem Speed.conj {s : ℕ} (hs : Speed g s) (z : G L) : Speed (z⁻¹*g*z) s := by
  obtain ⟨b,hb⟩ := hs
  refine ⟨2*len z + b,fun n => ?_⟩
  rw [conjugate_pow]
  obtain ⟨p,q⟩ := hb n
  have := len_conjugate (g^n) z
  have := len_conjugate' (g^n) z
  omega

theorem speed_pow_eq {s t n m : ℕ} (hs : Speed g s) (ht : Speed h t)
    (e : g^n = h^m) : s*n = t*m :=
  (hs.pow n).unique (e.symm ▸ ht.pow m)

theorem speed_pow_inv {s t n m : ℕ} (hs : Speed g s) (ht : Speed h t)
    (e : g^n = (h^m)⁻¹) : s*n = t*m :=
  (hs.pow n).unique (e.symm ▸ (ht.pow m).inv)

/-- One commensurable pair suffices. For two translations of the same
line the speed of the product is the sum or the absolute difference. -/
theorem line_speeds {s t z m k n : ℕ} (hs : Speed g s) (ht : Speed h t)
    (hz : Speed (g*h) z) (hc : Commute g h)
    (hn : 0 < n) (he : g^m = h^n * g^k) :
    z = s+t ∨ t = s+z ∨ s = z+t := by
  rcases Nat.le_total k m with le|le
  · obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_comm,pow_add] at he
    have e : h^n = g^p := (mul_right_cancel he).symm
    have a := speed_pow_eq ht hs e
    have b := speed_pow_eq hz hs (show (g*h)^n = g^(n+p) by rw [hc.mul_pow,e,pow_add])
    rw [Nat.mul_add] at b
    left
    apply Nat.mul_right_cancel hn
    rw [Nat.add_mul,b,a]
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,pow_add,← mul_assoc] at he
  have e : h^n = (g^p)⁻¹ := by
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_left
    exact mul_right_cancel (he.symm.trans (one_mul (g^m)).symm)
  have a := speed_pow_inv ht hs e
  rcases Nat.le_total n p with le|le
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    have b := speed_pow_inv hz hs (show (g*h)^n = (g^r)⁻¹ by
      rw [hc.mul_pow,e,Nat.add_comm,pow_add,mul_inv_rev,mul_inv_cancel_left])
    right; left
    apply Nat.mul_right_cancel hn
    rw [Nat.add_mul,a,b,Nat.mul_add]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  have b := speed_pow_eq hz hs (show (g*h)^(p+r) = g^r by
    rw [hc.mul_pow,e,Nat.add_comm,pow_add,mul_inv_cancel_right])
  right; right
  apply Nat.mul_right_cancel hn
  rw [Nat.add_mul,a,b,Nat.mul_add,Nat.add_comm]

theorem speed_contradiction {s t z D m k n : ℕ} (hs : Speed g s) (ht : Speed h t)
    (hz : Speed (g*h) z) (hc : Commute g h)
    (hn : 0 < n) (he : g^m = (h * g^k)^n)
    (bs : D < s ∧ s ≤ 2*D) (bt : D < t ∧ t ≤ 2*D) (bz : D < z ∧ z ≤ 2*D) : False := by
  rw [(hc.symm.pow_right k).mul_pow,← pow_mul] at he
  have := line_speeds hs ht hz hc hn he
  omega

end

end Trace
end OrientedLatticeShift
