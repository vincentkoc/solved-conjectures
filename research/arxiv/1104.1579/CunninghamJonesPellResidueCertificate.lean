import CunninghamJonesModularPellPower

/-! Two binary Pell powers give opposite zeros of the norm branch modulo 2^256. -/
namespace CunninghamChain.JonesPellGap

def modulus := 2^256
def plusIndex := 14811609311852526192050678265683761710695718980045719089318628918564402509024
def minusIndex := 43084435306805571519734814238660192215939273352774562930410163085392162310944

set_option maxRecDepth 6000 in
theorem plus_residue : 64*(xx plusIndex:ZMod modulus)+111*yy plusIndex=0 := by
  have h : let p := binaryPair modulus plusIndex;64*p.1+111*p.2=0 := by decide +kernel
  rw [binaryPair_spec] at h
  exact h

set_option maxRecDepth 6000 in
theorem minus_residue : 64*(xx minusIndex:ZMod modulus)-111*yy minusIndex=0 := by
  have h : let p := binaryPair modulus minusIndex;64*p.1-111*p.2=0 := by decide +kernel
  rw [binaryPair_spec] at h
  exact h

private theorem sum_divisible {a b : ℕ}
    (p : 64*(xx a:ZMod modulus)+111*yy a=0) (m : 64*(xx b:ZMod modulus)-111*yy b=0) :
    modulus∣yy (a+b) := by
  have eq : (111:ZMod modulus)*yy (a+b)=0 := by
    rw [yy,Pell.yn_add]
    push_cast
    change 111*((xx a:ZMod modulus)*yy b+yy a*xx b)=0
    linear_combination (xx b:ZMod modulus)*p-(xx a:ZMod modulus)*m
  have d : modulus∣111*yy (a+b) := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast;exact eq)
  exact (by decide : modulus.Coprime 111).dvd_of_dvd_mul_left d

theorem index_floor {i : ℕ} (h : 64*(xx i:ZMod modulus)+111*yy i=0 ∨ 64*(xx i:ZMod modulus)-111*yy i=0) :
    plusIndex ≤ i := by
  have step (r : ℕ) (rp : 0<r) (d : modulus∣yy (i+r)) : 2^255 ≤ i+r :=
    Nat.le_of_dvd (by omega) (pell_dyadic_rank 253 (i+r) d)
  have sum : plusIndex+minusIndex=2^255 := by decide
  have order : plusIndex ≤ minusIndex := by decide
  rcases h with p|m
  · have v := step minusIndex (by decide) (sum_divisible p minus_residue)
    omega
  · have v := step plusIndex (by decide) (by simpa only [Nat.add_comm] using sum_divisible plus_residue m)
    omega

#print axioms plus_residue
#print axioms minus_residue
#print axioms index_floor
end CunninghamChain.JonesPellGap
