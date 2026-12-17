import OrientedShift

/-! Check all eight target signatures against the standalone proofs.
Only the local library and its pinned dependencies are in scope. -/

set_option autoImplicit false
namespace OrientedLatticeShift

example (k : ℕ) (hc : HasContinuous 2 k) : 7 ≤ k :=
  plane_lower k hc

example : ContinuousTo 2 R7 :=
  plane_upper

example (k : ℕ) (hc : HasContinuous 3 k) : 8 ≤ k :=
  three_lower k hc

example (d : ℕ) (hd : 3 ≤ d) : ContinuousTo d T8 :=
  higher_upper d hd

example (d : ℕ) (hd : 1 < d) (k : ℕ) (hc : HasBorel d k) : 5 ≤ k :=
  borel_lower d hd k hc

example (d : ℕ) (hd : 1 < d) : BorelTo d P5 :=
  borel_upper d hd

example (d : ℕ) (hd : 1 < d) :
    IsLeast {k : ℕ | HasContinuous d k} (if d = 2 then 7 else 8) :=
  continuous_number d hd

example (d : ℕ) (hd : 1 < d) :
    IsLeast {k : ℕ | HasBorel d k} 5 :=
  borel_number d hd

end OrientedLatticeShift

#print axioms OrientedLatticeShift.plane_lower
#print axioms OrientedLatticeShift.plane_upper
#print axioms OrientedLatticeShift.plane_number
#print axioms OrientedLatticeShift.borel_lower
#print axioms OrientedLatticeShift.borel_upper
#print axioms OrientedLatticeShift.borel_number
#print axioms OrientedLatticeShift.Ribbon.short_motion
#print axioms OrientedLatticeShift.Tokens.no_two
#print axioms OrientedLatticeShift.Tokens.Sparse.no_seven
#print axioms OrientedLatticeShift.three_lower

#print axioms OrientedLatticeShift.Circuit.Rotor.raised
#print axioms OrientedLatticeShift.Circuit.Survey.Atlas.transfer
#print axioms OrientedLatticeShift.Circuit.Dial.Panel.swing
#print axioms OrientedLatticeShift.higher_upper
#print axioms OrientedLatticeShift.continuous_number
