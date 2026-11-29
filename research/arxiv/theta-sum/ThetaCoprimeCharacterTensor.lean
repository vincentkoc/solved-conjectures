import ThetaConductorDecay
import ThetaShortPrimeOrthogonality

/-! Primitive tensor products at coprime levels for the mixed prime-coordinate correlations. -/
namespace Arxiv.«2501.03234».ThetaCoprimeCharacterTensor
open Finset Complex DirichletCharacter
noncomputable section
variable {d p : ℕ} [NeZero d] [NeZero p]

def tensor (η : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ p) : DirichletCharacter ℂ (d*p) :=
  changeLevel (Nat.dvd_mul_right d p) η*changeLevel (Nat.dvd_mul_left p d) χ

theorem primitive (hd : d.Coprime p) {η : DirichletCharacter ℂ d} {χ : DirichletCharacter ℂ p}
    (hη : η.IsPrimitive) (hχ : χ.IsPrimitive) : (tensor η χ).IsPrimitive := by
  let a := changeLevel (Nat.dvd_mul_right d p) η
  let b := changeLevel (Nat.dvd_mul_left p d) χ
  have A : a.conductor=d := (conductor_changeLevel ..).trans hη
  have B : b.conductor=p := (conductor_changeLevel ..).trans hχ
  have x := conductor_mul_dvd_lcm_conductor (a*b) b⁻¹
  have y := conductor_mul_dvd_lcm_conductor (a*b) a⁻¹
  rw [mul_inv_cancel_right,conductor_inv,A,B] at x
  rw [mul_right_comm,mul_inv_cancel,one_mul,conductor_inv,A,B] at y
  have D := hd.dvd_of_dvd_mul_right (x.trans (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)))
  have P := hd.symm.dvd_of_dvd_mul_right (y.trans (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)))
  exact Nat.dvd_antisymm (conductor_dvd_level _) (hd.mul_dvd_of_dvd_of_dvd D P)

theorem injective_right (η : DirichletCharacter ℂ d) : Function.Injective (tensor (p:=p) η) := by
  intro χ ψ h
  change _*changeLevel _ χ=_*changeLevel _ ψ at h
  exact changeLevel_injective _ (mul_left_cancel h)

theorem natValue (η : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ p) (n : ℕ) :
    tensor η χ (n:ZMod (d*p))=η (n:ZMod d)*χ (n:ZMod p) := by
  by_cases h : n.Coprime (d*p)
  · let u := ZMod.unitOfCoprime n h
    have U : (u:ZMod (d*p))=n := ZMod.coe_unitOfCoprime _ _
    rw [←U,tensor,MulChar.mul_apply,changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd,U,
      ZMod.cast_natCast (Nat.dvd_mul_right d p),ZMod.cast_natCast (Nat.dvd_mul_left p d)]
  · rw [MulChar.map_nonunit _ (fun hi => h ((ZMod.isUnit_iff_coprime _ _).mp hi))]
    by_cases a : n.Coprime d
    · have b : ¬n.Coprime p := fun b => h (Nat.coprime_mul_iff_right.mpr ⟨a,b⟩)
      rw [MulChar.map_nonunit χ (fun hi => b ((ZMod.isUnit_iff_coprime _ _).mp hi)),mul_zero]
    · rw [MulChar.map_nonunit η (fun hi => a ((ZMod.isUnit_iff_coprime _ _).mp hi)),zero_mul]

theorem inv (η : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ p) : (tensor η χ)⁻¹=tensor η⁻¹ χ⁻¹ := by
  simp [tensor,mul_inv_rev,mul_comm]

#print axioms primitive
#print axioms injective_right
#print axioms natValue
#print axioms inv
end
end Arxiv.«2501.03234».ThetaCoprimeCharacterTensor
