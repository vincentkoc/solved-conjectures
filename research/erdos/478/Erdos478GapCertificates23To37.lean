import Erdos478BinaryPolynomialWitnesses

/-! Modular factor and Frobenius certificates at prime gap lengths 23, 29, 31, 37.
Each proof checks the polynomial factors, both Bézout identities, and the
power residue on the factor of degree two less than the gap. -/

namespace Erdos478.FrobeniusCertificates

set_option maxRecDepth 50000
set_option maxHeartbeats 120000000

/-- At 5, the 21th Frobenius power moves exactly two of the 23 roots. -/
theorem certified_23 : certifiedLength 23 := by
  refine ⟨5,21,
    [4,1,0,4,1,2,4,0,1,1,0,0,0,2,0,4,1,2,4,0,1],
    [1,1],
    [4,0,0,0,0,4,3,3,4,4,1,1,3,4,4,4,2,4,2,2,1,4],
    [3,2,0,0,0,1,2,0,0,1,2,0,0,1,2,0,0,1,2,0,0,1,2],
    [3],
    [2,4],by decide,?_⟩
  unfold passes checkUnit
  decide +kernel

/-- At 37, the 27th Frobenius power moves exactly two of the 29 roots. -/
theorem certified_29 : certifiedLength 29 := by
  refine ⟨37,27,
    [34,14,20,2,34,0,7,14,15,28,1,14,15,19,8,14,17,11,25,19,14,26,27,36,36,34,4],
    [25,34],
    [2,24,18,7,35,24,2,1,9,30,27,14,36,19,6,34,10,21,35,28,12,32,29,22,19,18,0,5],
    [30,2,3,35,33,30,0,14,3,11,23,33,21,12,29,2,25,24,15,25,32,0,24,13,16,29,14,19,33],
    [22],
    [2,11],by decide,?_⟩
  unfold passes checkUnit
  decide +kernel

/-- At 37, the 29th Frobenius power moves exactly two of the 31 roots. -/
theorem certified_31 : certifiedLength 31 := by
  refine ⟨37,29,
    [14,28,0,21,7,15,31,23,13,7,15,14,16,8,1,15,22,31,34,8,30,7,23,1,1,18,25,26,7],
    [29,9],
    [25,24,33,31,8,9,27,16,20,3,25,14,3,13,12,9,2,21,31,2,17,4,3,7,32,21,11,2,25,6],
    [2,6,9,32,30,30,23,19,7,23,11,18,8,29,29,7,10,7,2,26,2,30,18,27,32,29,27,36,12,20,1],
    [35],
    [14,36],by decide,?_⟩
  unfold passes checkUnit
  decide +kernel

/-- At 5, the 35th Frobenius power moves exactly two of the 37 roots. -/
theorem certified_37 : certifiedLength 37 := by
  refine ⟨5,35,
    [4,1,0,4,1,0,4,1,1,2,2,1,0,1,4,0,2,2,1,2,2,1,2,2,1,2,2,1,1,4,0,1,1,1,3],
    [1,1],
    [4,0,0,0,0,0,0,3,2,1,1,0,3,4,4,2,0,0,0,0,0,0,0,0,0,0,0,2,3,4,4,0,2,1,1,3],
    [1,4,2,3,2,3,4,0,1,3,2,0,0,4,0,2,3,2,2,0,4,0,1,0,3,3,1,4,4,4,0,4,1,3,2,4,1],
    [3],
    [2,4],by decide,?_⟩
  unfold passes checkUnit
  decide +kernel

#print axioms certified_23
#print axioms certified_29
#print axioms certified_31
#print axioms certified_37
end Erdos478.FrobeniusCertificates
