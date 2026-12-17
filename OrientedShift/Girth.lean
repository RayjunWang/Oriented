import OrientedShift.Tokens
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

/-! Seven moves on a graph of girth at least eight. A height certificate
checks the radius-three tree around each vertex. First follow each token
in turn to form a closed walk. Its small support leaves one vacancy. -/

set_option autoImplicit false

namespace OrientedLatticeShift
namespace Tokens

open Trace

noncomputable section

variable {V : Type} {E : Network V} {a b : Edge E} {u v w : List (Edge E)}
  {x y z : Frame V} {r s t : V}

/-- A vertex either has height at least four, or it has no horizontal
neighbor and at most one descending neighbor. -/
structure Height (E : Network V) (r : V) (d : V → ℕ) : Prop where
  base : d r = 0
  lip : ∀ a : Edge E, d a.dst ≤ d a.src + 1
  change : ∀ a : Edge E, d a.src ≤ 3 → d a.src ≠ d a.dst
  down : ∀ a b : Edge E, a.src = b.src → d a.src ≤ 3 →
    d a.dst < d a.src → d b.dst < d b.src → a = b

def Sparse (E : Network V) : Prop := ∀ r, ∃ d, Height E r d

def Walk : List (Edge E) → V → V → Prop
  | [], r, s => r = s
  | a::u, r, s => r = a.src ∧ Walk u a.dst s

def Reversal (u : List (Edge E)) := ∃ p a q, u = p ++ a::bar a::q

@[simp] theorem walk_nil : Walk ([] : List (Edge E)) r s ↔ r = s := Iff.rfl

theorem walk_cons : Walk (a::u) r s ↔ r = a.src ∧ Walk u a.dst s := Iff.rfl

theorem Walk.append (h : Walk u r s) (k : Walk v s t) : Walk (u++v) r t := by
  induction u generalizing r with
  | nil => exact (walk_nil.mp h).symm ▸ k
  | cons a u ih =>
    obtain ⟨e,l⟩ := walk_cons.mp h
    exact walk_cons.mpr ⟨e,ih l⟩

theorem Walk.split (h : Walk (u++v) r s) : ∃ t, Walk u r t ∧ Walk v t s := by
  induction u generalizing r with
  | nil => exact ⟨r,rfl,h⟩
  | cons a u ih =>
    obtain ⟨e,l⟩ := walk_cons.mp h
    obtain ⟨t,ht,k⟩ := ih l
    exact ⟨t,walk_cons.mpr ⟨e,ht⟩,k⟩

theorem Walk.bound {d : V → ℕ} (hd : Height E r d) (h : Walk u s r) :
    d s ≤ u.length := by
  induction u generalizing s with
  | nil => rw [walk_nil.mp h,hd.base]; exact Nat.zero_le _
  | cons a u ih =>
    obtain ⟨e,l⟩ := walk_cons.mp h
    have k := hd.lip (bar a)
    rw [bar_src,bar_dst] at k
    rw [e,List.length_cons]
    have := ih l
    omega

theorem Reversal.cons (a : Edge E) (h : Reversal u) : Reversal (a::u) := by
  obtain ⟨p,b,q,rfl⟩ := h
  exact ⟨a::p,b,q,rfl⟩

theorem Height.climb {d : V → ℕ} (hd : Height E r d) (h : Walk u a.dst r)
    (e : d a.src < d a.dst) (size : d a.dst + u.length ≤ 7) :
    Reversal (a::u) := by
  induction u generalizing a with
  | nil => rw [walk_nil.mp h,hd.base] at e; omega
  | cons b u ih =>
    have l := h.bound hd
    have k : d a.dst ≤ 3 := by omega
    obtain ⟨eq,hb⟩ := walk_cons.mp h
    have ch := hd.change b (eq ▸ k)
    by_cases he : d b.src < d b.dst
    · apply Reversal.cons
      apply ih hb he
      have := hd.lip b
      rw [eq,List.length_cons] at size
      omega
    have eb : b = bar a := hd.down b (bar a) eq.symm (eq ▸ k) (by omega) e
    subst b
    exact ⟨[],a,u,rfl⟩

theorem Sparse.reversal (ht : Sparse E) (h : Walk u r r)
    (hn : u ≠ []) (le : u.length ≤ 7) : Reversal u := by
  obtain ⟨d,hd⟩ := ht r
  cases u with
  | nil => contradiction
  | cons a u =>
    obtain ⟨e,k⟩ := walk_cons.mp h
    have z : d a.src = 0 := e ▸ hd.base
    have l := hd.change a (by omega)
    have := hd.lip a
    rw [List.length_cons] at le
    exact hd.climb k (by omega) (by omega)

theorem Reversal.not_reduced (h : Reversal u) : ¬ Reduced u := by
  obtain ⟨p,a,q,rfl⟩ := h
  intro e
  exact (red_cons.mp e.right).2 (first_cons_self _ _)

def Within (S : Finset V) (u : List (Edge E)) : Prop :=
  ∀ a ∈ u, a.src ∈ S ∧ a.dst ∈ S

theorem Walk.ending {S : Finset V} (h : Walk u r s) (e : r ∈ S) (l : Within S u) :
    s ∈ S := by
  induction u generalizing r with
  | nil => rw [← walk_nil.mp h]; exact e
  | cons a u ih =>
    exact ih (walk_cons.mp h).2 (l a (by simp)).2
      (fun b hb => l b (List.mem_cons_of_mem _ hb))

/-- Erasing an immediate reversal loses at most one vertex. -/
theorem Sparse.small (ht : Sparse E) {u : List (Edge E)} (h : Walk u r r)
    (le : u.length ≤ 7) : ∃ S : Finset V, r ∈ S ∧ Within S u ∧ 2*S.card ≤ u.length+2 := by
  classical
  by_cases hn : u = []
  · subst u
    exact ⟨{r},by simp,by simp [Within],by simp⟩
  obtain ⟨p,a,q,hu⟩ := ht.reversal h hn le
  subst u
  obtain ⟨s,hp,hs⟩ := h.split
  obtain ⟨e,hb⟩ := walk_cons.mp hs
  have hq : Walk q s r := by rw [e]; exact (walk_cons.mp hb).2
  simp only [List.length_append,List.length_cons] at le
  have hm : (p++q).length ≤ 7 := by rw [List.length_append]; omega
  obtain ⟨S,hr,k,hs⟩ := ht.small (hp.append hq) hm
  have ha : a.src ∈ S := e ▸ hp.ending hr (fun b hb => k b (List.mem_append.mpr (.inl hb)))
  refine ⟨insert a.dst S,Finset.mem_insert_of_mem hr,?_,?_⟩
  · intro b hb
    have transfer (l : b ∈ p ++ q) : b.src ∈ insert a.dst S ∧ b.dst ∈ insert a.dst S :=
      ⟨Finset.mem_insert_of_mem (k _ l).1,Finset.mem_insert_of_mem (k _ l).2⟩
    simp only [List.mem_append,List.mem_cons] at hb
    rcases hb with he|rfl|rfl|he
    · exact transfer (List.mem_append.mpr (.inl he))
    · simp [ha]
    · simp [ha]
    exact transfer (List.mem_append.mpr (.inr he))
  have := Finset.card_insert_le a.dst S
  rw [List.length_append] at hs
  simp only [List.length_append,List.length_cons]
  omega
termination_by u.length
decreasing_by subst u; simp only [List.length_append,List.length_cons]; omega

theorem tracks (h : Run (tokens E) u x y) :
    ∃ p q w, Walk p (x 0) (y 0) ∧ Walk q (x 2) (y 2) ∧ Walk w (x 1) (y 1) ∧
      (∀ a ∈ u, a ∈ p++q++w) ∧ (p++q++w).length = u.length := by
  induction u generalizing x with
  | nil =>
    cases run_nil.mp h
    exact ⟨[],[],[],by simp⟩
  | cons a u ih =>
    obtain ⟨s,k,h'⟩ := run_cons.mp h
    obtain ⟨p,q,w,hp,hq,hw,hm,hl⟩ := ih h'
    obtain ⟨i,l,m,n⟩ := (show Step _ _ _ from k)
    simp only [List.mem_append] at hm
    simp only [List.length_append] at hl
    fin_cases i
    · refine ⟨a::p,q,w,walk_cons.mpr ⟨l,by rw [← m]; exact hp⟩,
        by rw [← n 2 (by decide)]; exact hq,by rw [← n 1 (by decide)]; exact hw,?_,?_⟩
      · intro b hb
        simp only [List.mem_cons,List.mem_append] at hb ⊢
        rcases hb with rfl|hb
        · tauto
        have := hm b hb
        tauto
      simp only [List.length_append,List.length_cons]; omega
    · refine ⟨p,q,a::w,by rw [← n 0 (by decide)]; exact hp,by rw [← n 2 (by decide)]; exact hq,
        walk_cons.mpr ⟨l,by rw [← m]; exact hw⟩,?_,?_⟩
      · intro b hb
        simp only [List.mem_cons,List.mem_append] at hb ⊢
        rcases hb with rfl|hb
        · tauto
        have := hm b hb
        tauto
      simp only [List.length_append,List.length_cons]; omega
    refine ⟨p,a::q,w,by rw [← n 0 (by decide)]; exact hp,
      walk_cons.mpr ⟨l,by rw [← m]; exact hq⟩,by rw [← n 1 (by decide)]; exact hw,?_,?_⟩
    · intro b hb
      simp only [List.mem_cons,List.mem_append] at hb ⊢
      rcases hb with rfl|hb
      · tauto
      have := hm b hb
      tauto
    simp only [List.length_append,List.length_cons]; omega

theorem sparse_support (ht : Sparse E) (p : Run (tokens E) u x (turn x)) (le : u.length ≤ 7) :
    ∃ S : Finset V, Within S u ∧ S.card ≤ 4 := by
  obtain ⟨w,q,v,hw,hq,hv,e,l⟩ := tracks p
  have h : Walk (w++q++v) (x 0) (x 0) := (hw.append hq).append hv
  obtain ⟨S,_,k,hs⟩ := ht.small h (by rwa [l])
  exact ⟨S,fun a ha => k a (e a ha),by omega⟩

def Vacant (S : Finset V) (x : Frame V) (r : V) : Prop :=
  (∀ i, x i ∈ S) ∧ r ∈ S ∧ ∀ i, x i ≠ r

theorem Vacant.unique {S : Finset V} (hr : Vacant S x r) (hs : Vacant S x s)
    (size : S.card ≤ 4) : r = s := by
  classical
  by_contra h
  let T := (Finset.univ : Finset (Fin 3)).map x
  have card : T.card = 3 := by simp [T]
  have nr : r ∉ T := by simpa [T] using hr.2.2
  have ns : s ∉ insert r T := by simpa [T,Ne.symm h] using hs.2.2
  have sub : insert s (insert r T) ⊆ S := by
    intro t he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hs.2.1
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hr.2.1
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact hr.1 i
  have p := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem ns,Finset.card_insert_of_notMem nr,card] at p
  omega

theorem vacancy_walk {S : Finset V} (h : Run (tokens E) u x y) (le : S.card ≤ 4)
    (within : Within S u) (hx : Vacant S x r) (hy : Vacant S y s) : Walk u.reverse s r := by
  induction u generalizing x r with
  | nil =>
    cases run_nil.mp h
    exact hy.unique hx le
  | cons a u ih =>
    obtain ⟨z,k,p⟩ := run_cons.mp h
    change Step _ _ _ at k
    obtain ⟨l,m⟩ := within a (by simp)
    have e := hx.unique ⟨hx.1,m,k.vacant⟩ le
    have hz : Vacant S z a.src := by
      refine ⟨?_,l,k.rev.vacant⟩
      obtain ⟨i,_,d,g⟩ := k
      intro j
      by_cases eq : j = i
      · rw [eq,d]; exact m
      rw [g _ eq]; exact hx.1 j
    rw [List.reverse_cons]
    exact (ih p (fun b hb => within _ (List.mem_cons_of_mem _ hb)) hz).append
      (walk_cons.mpr ⟨rfl,e.symm⟩)

theorem Sparse.no_seven (ht : Sparse E) : ¬ Short E 7 := by
  rintro ⟨x,v,h,hl⟩
  have le := Nat.le_trans (normal_short v) hl
  have p := h.shorten
  have red := normal_red v
  generalize normal v = u at p le red
  obtain ⟨S,k,size⟩ := sparse_support ht p le
  have hi (i : Fin 3) : x i ∈ S := by
    obtain ⟨a,ha,e⟩ := covers p i
    rw [e]; exact (k _ ha).1
  have hn : u ≠ [] := List.length_pos_iff.mp (turn_nonempty p)
  have ex : ∃ r, Vacant S x r := by
    cases u with
    | nil => contradiction
    | cons a u =>
      obtain ⟨_,he,_⟩ := run_cons.mp p
      exact ⟨a.dst,hi,(k _ (by simp)).2,Step.vacant he⟩
  obtain ⟨r,hr⟩ := ex
  have hy : Vacant S (turn x) r :=
    ⟨fun i => hi (prev i),hr.2.1,fun i => hr.2.2 (prev i)⟩
  have w := vacancy_walk p size k hr hy
  exact (ht.reversal w (by simpa using hn) (by simpa using le)).not_reduced red.reverse

end

end Tokens
end OrientedLatticeShift
