import OrientedShift.BorelLower
import OrientedShift.BorelUpper

set_option autoImplicit false

namespace OrientedLatticeShift

theorem borel_number (d : ℕ) (hd : 1 < d) :
    IsLeast {k : ℕ | HasBorel d k} 5 :=
  ⟨⟨P5, oriented_P5, borel_upper d hd⟩, fun k hc => borel_lower d hd k hc⟩

end OrientedLatticeShift
