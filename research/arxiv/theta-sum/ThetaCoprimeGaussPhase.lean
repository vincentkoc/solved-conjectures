import ThetaCoprimeCharacterTensor
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! The moving-prime phase in the Gauss sum of a coprime tensor product. -/
namespace Arxiv.«2501.03234».ThetaCoprimeGaussPhase
open Finset Complex DirichletCharacter ThetaCoprimeCharacterTensor
open scoped ZMod
noncomputable section
variable {d p : ℕ} [NeZero d] [NeZero p]

def address (u : ZMod d × ZMod p) : ℕ := p*u.1.val+d*u.2.val

private theorem left (u : ZMod d × ZMod p) : (address u:ZMod d)=(p:ZMod d)*u.1 := by simp [address]
private theorem right (u : ZMod d × ZMod p) : (address u:ZMod p)=(d:ZMod p)*u.2 := by simp [address]

theorem coordinates (hc : d.Coprime p) : Function.Bijective (fun u : ZMod d × ZMod p => (address u:ZMod (d*p))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp only [Fintype.card_prod,ZMod.card]⟩
  intro u v h
  have a := congrArg (fun x : ZMod (d*p) => (ZMod.cast x:ZMod d)) h
  have b := congrArg (fun x : ZMod (d*p) => (ZMod.cast x:ZMod p)) h
  dsimp only at a b
  simp only [ZMod.cast_natCast (Nat.dvd_mul_right d p),left] at a
  simp only [ZMod.cast_natCast (Nat.dvd_mul_left p d),right] at b
  have hp := (ZMod.isUnit_iff_coprime p d).mpr hc.symm
  have hd := (ZMod.isUnit_iff_coprime d p).mpr hc
  exact Prod.ext (hp.mul_right_inj.mp a) (hd.mul_right_inj.mp b)

private theorem additive (u : ZMod d × ZMod p) :
    ZMod.stdAddChar (address u:ZMod (d*p))=ZMod.stdAddChar u.1*ZMod.stdAddChar u.2 := by
  conv_rhs => rw [←ZMod.natCast_zmod_val u.1,←ZMod.natCast_zmod_val u.2]
  simp only [ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
  rw [←Complex.exp_add]
  congr 1
  push_cast [address]
  have h₁ : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h₂ : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp

theorem original (hc : d.Coprime p) (η : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ p) :
    gaussSum (tensor η χ) ZMod.stdAddChar=
      η (p:ZMod d)*χ (d:ZMod p)*gaussSum η ZMod.stdAddChar*gaussSum χ ZMod.stdAddChar := by
  classical
  let F := fun n : ZMod (d*p) => tensor η χ n*ZMod.stdAddChar n
  have T := Fintype.sum_bijective (fun u : ZMod d × ZMod p => (address u:ZMod (d*p))) (coordinates hc)
    (fun u => F (address u)) F (fun _ => rfl)
  change ∑ n,F n=_
  rw [←T]
  simp only [F,natValue,left,right,map_mul,additive]
  rw [Fintype.sum_prod_type]
  simp only [gaussSum,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;ring

#print axioms coordinates
#print axioms original
end
end Arxiv.«2501.03234».ThetaCoprimeGaussPhase
