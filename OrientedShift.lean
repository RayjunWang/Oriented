import OrientedShift.Eight
import OrientedShift.Seven
import OrientedShift.BorelNumber
import OrientedShift.PlaneUpper
import OrientedShift.Six
import OrientedShift.Reduction

set_option autoImplicit false

namespace OrientedLatticeShift

theorem plane_number : IsLeast {k : ℕ | HasContinuous 2 k} 7 :=
  ⟨⟨R7, oriented_R7, plane_upper⟩, fun _ hc => plane_lower _ hc⟩

theorem continuous_number (d : ℕ) (hd : 1 < d) :
    IsLeast {k : ℕ | HasContinuous d k} (if d = 2 then 7 else 8) :=
  continuous_from_milestones plane_lower plane_upper three_lower higher_upper d hd

end OrientedLatticeShift
