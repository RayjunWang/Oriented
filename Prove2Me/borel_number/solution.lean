import Definitions.Def_OrientedLatticeShift
import Theorems.Thm_OrientedLatticeShift_borel_lower
import Theorems.Thm_OrientedLatticeShift_borel_upper

set_option autoImplicit false
open OrientedLatticeShift

theorem solution (d : ℕ) (hd : 1 < d) :
    IsLeast {k : ℕ | HasBorel d k} 5 :=
  ⟨⟨P5, oriented_P5, borel_upper d hd⟩, fun k hc => borel_lower d hd k hc⟩
