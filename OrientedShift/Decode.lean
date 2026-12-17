import OrientedShift.Erase

/-! Decoding small finite witnesses. The table hash is only an index.
Every required route is checked against its actual endpoints. -/

set_option autoImplicit false
namespace OrientedLatticeShift
namespace Certificate
open Trace Tokens Sites Faces

def arcBit (k M x y : ℕ) := Check.bit M (k*x+y) == 1

def edgeBit (n M x y : ℕ) : Bool :=
  x != y && (n == 0 || (x < n && y < n && arcBit n M x y && arcBit n M y x))

def graph (n M : ℕ) : Network ℕ where
  adj x y := edgeBit n M x y
  rev := by
    intro x y h
    simp only [edgeBit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at *
    exact ⟨h.1.symm,h.2.imp_right (fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨⟨b,a⟩,d⟩,c⟩)⟩
  ne := by
    intro x y h; simp only [edgeBit,Bool.and_eq_true,bne_iff_ne] at h; exact h.1

def chain (c : ℕ) : ℕ → List ℕ → Route
  | b, [] => [(b,c)]
  | b, i::l => (b,i)::chain c i l

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n = 0 then [] else ((n &&& 63)-1) :: unpack k (n >>> 6)

def key (a b c d : ℕ) := ((a*7+b)*7+c)*7+d

def fetch (W m s T a b c d : ℕ) :=
  let r := (key a b c d * s % 2411) % m
  let v := (T >>> (r*W)) &&& ((1 <<< W)-1)
  chain c b (unpack 6 v)

def route (W m s T a b c d : ℕ) : Route :=
  if b < c then fetch W m s T a b c d
  else if c < b then reverse (fetch W m s T a c b d) else []

def pathOK (n M a d c : ℕ) : ℕ → Route → Bool
  | b, [] => b == c
  | b, (x,y)::u => b == x && edgeBit n M x y && x != a && y != a && x != d && y != d &&
    pathOK n M a d c y u

def routeOK (n M D a b c d : ℕ) (u : Route) : Bool :=
  u.length ≤ D && pathOK n M a d c b u

def each (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => below f n && f n

theorem each_ok {f : ℕ → Bool} (h : each f) (i : Fin 7) : f i := by
  simp only [each,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  exact h₆

theorem below_ok {f : ℕ → Bool} {n : ℕ} (h : below f n) {i : ℕ} (e : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with l|rfl
    · exact ih h.1 l
    exact h.2

noncomputable section
variable {n M D W m s T a b c d : ℕ} {u : Route} {E : Network ℕ}

theorem route_rev (W m s T a b c d : ℕ) :
    route W m s T a c b d = reverse (route W m s T a b c d) := by
  unfold route
  split_ifs <;> first | omega | rfl | simp

def SafePath (E : Network ℕ) (D a b c d : ℕ) (u : List (Edge E)) : Prop :=
  Walk u b c ∧ (∀ e ∈ u, ¬e.has a ∧ ¬e.has d) ∧ u.length ≤ D

theorem walk_rev {w : List (Edge E)} (h : Walk w b c) : Walk (back w) c b := by
  induction w generalizing b with
  | nil => exact (walk_nil.mp h).symm
  | cons x w ih =>
    obtain ⟨e,l⟩ := walk_cons.mp h
    rw [back_cons]
    exact (ih l).append (walk_cons.mpr ⟨rfl,e.symm⟩)

theorem SafePath.rev {w : List (Edge E)} (h : SafePath E D a b c d w) :
    SafePath E D a c b d (back w) := by
  refine ⟨walk_rev h.1,?_,by rw [length_back]; exact h.2.2⟩
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  simpa only [bar_has] using h.2.1 q (List.mem_reverse.mp hq)

theorem check_path (h : pathOK n M a d c b u) :
    Walk (liftPath (graph n M) u) b c ∧
    (∀ e ∈ liftPath (graph n M) u, ¬e.has a ∧ ¬e.has d) ∧
    (liftPath (graph n M) u).length = u.length := by
  induction u generalizing b with
  | nil => simp [pathOK] at h; simp [h]
  | cons t u ih =>
    obtain ⟨i,j⟩ := t
    simp only [pathOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl,edge⟩,i₁⟩,j₁⟩,i₂⟩,j₂⟩,ok⟩ := h
    obtain ⟨w,p,l⟩ := ih ok
    rw [lift_cons,single,dif_pos (show (graph n M).adj _ _ from edge),List.singleton_append]
    refine ⟨walk_cons.mpr ⟨rfl,w⟩,?_,by simp [l]⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|k
    · exact ⟨fun z => z.elim i₁.symm j₁.symm,fun z => z.elim i₂.symm j₂.symm⟩
    exact p e k

theorem check_route (h : routeOK n M D a b c d u) :
    SafePath (graph n M) D a b c d (liftPath (graph n M) u) := by
  simp only [routeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨w,e,l⟩ := check_path h.2
  exact ⟨w,e,l ▸ h.1⟩

def plan (n M W m s T : ℕ) : Paths (Fin 7) (graph n M) :=
  fun a b c d => liftPath (graph n M) (route W m s T a b c d)

end

end Certificate
end OrientedLatticeShift
