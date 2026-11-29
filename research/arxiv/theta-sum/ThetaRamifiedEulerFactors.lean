import ThetaRamifiedEulerApproximation
import ThetaProductCutoff
import ThetaFinitePhaseApproximation
import ThetaRamifiedCharacterMean

/-! Ramified and unramified Euler factors in an odd conductor layer. -/
namespace Arxiv.«2501.03234».ThetaRamifiedEulerFactors
open Finset Filter DirichletCharacter ThetaConductorFactorProduct ThetaShiftedEulerSeries
open ThetaRamifiedEulerApproximation ThetaProductCutoff ThetaUniformCorrectionProduct
noncomputable section

def ramValue (t : OddPrime) : ℝ := 1+1/((t.val:ℝ)^2-1)
def ram (q : ℕ) (s : Finset OddPrime) := s.filter (fun t => t.val∣q)
def free (q : ℕ) (s : Finset OddPrime) := s.filter (fun t => ¬t.val∣q)
def scalar (q : ℕ) (s : Finset OddPrime) := ∏ t∈ram q s,ramValue t
def localEnergy (q : ℕ) (t : OddPrime) : ℝ :=
  if t.val∣q then ramValue t^2 else ThetaLocalConductorFactor.factor t.val
def finiteEnergy (q : ℕ) (s : Finset OddPrime) := ∏ t∈s,localEnergy q t

variable {q : ℕ} [NeZero q]
def finiteAmplitude (s : Finset OddPrime) (χ : DirichletCharacter ℂ q) :=
  (2-χ 2)^2*partialCorrection (family s) χ*localProduct (numbers s) χ^2

omit [NeZero q] in
theorem unit_value {t : ℕ} (ht : t.Prime) (nd : ¬t∣q) (χ : DirichletCharacter ℂ q) :
    ‖χ (t:ZMod q)‖=1 := χ.unit_norm_eq_one (ZMod.unitOfCoprime t (ht.coprime_iff_not_dvd.mpr nd))

theorem unit_local (t : OddPrime) (nd : ¬t.val∣q) (χ : DirichletCharacter ℂ q) :
    (1+correction χ (prime t))*((1-χ (t.val:ZMod q)/(t.val:ℂ))⁻¹)^2 =
      localValue t.val (χ (t.val:ZMod q)) := by
  have hn : t.val≠2 := by have := t.property.2;omega
  have hz : χ (t.val:ZMod q)≠0 := norm_pos_iff.mp (by rw [unit_value t.property.1 nd χ];norm_num)
  have ht' : 0<(t.val:ℝ)-1 := by
    have h : (3:ℝ)≤t.val := by exact_mod_cast t.property.2
    linarith
  have h₀ : (t.val:ℂ)≠0 := by exact_mod_cast t.property.1.ne_zero
  have h₁ : (t.val:ℂ)-1≠0 := by exact_mod_cast ht'.ne'
  have h₂ : (t.val:ℂ)^2-1≠0 := by exact_mod_cast (show (t.val:ℝ)^2-1≠0 by nlinarith)
  simp only [correction,prime,ThetaDirichletEuler.factor,hn,nd,if_false,
    ThetaDirichletRows.symbol,MulChar.inv_apply_eq_inv',Complex.ofReal_div,
    Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one,localValue]
  simp only [inv_pow,div_eq_mul_inv]
  congr 1
  field_simp
  ring

omit [NeZero q] in
theorem ramified_local (t : OddPrime) (hd : t.val∣q) (χ : DirichletCharacter ℂ q) :
    (1+correction χ (prime t))*((1-χ (t.val:ZMod q)/(t.val:ℂ))⁻¹)^2 = (ramValue t:ℂ) := by
  have hn : t.val≠2 := by have := t.property.2;omega
  have hz : ¬IsUnit (t.val:ZMod q) := fun h => (t.property.1.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime _ _).mp h)) hd
  simp [correction,prime,ThetaDirichletEuler.factor,hn,hd,MulChar.map_nonunit _ hz,ramValue]

theorem each (t : OddPrime) (χ : DirichletCharacter ℂ q) :
    (1+correction χ (prime t))*((1-χ (t.val:ZMod q)/(t.val:ℂ))⁻¹)^2 =
      if t.val∣q then (ramValue t:ℂ) else localValue t.val (χ (t.val:ZMod q)) := by
  split_ifs with h
  · exact ramified_local t h χ
  · exact unit_local t h χ

theorem mixed (s : Finset OddPrime) (χ : DirichletCharacter ℂ q) : finiteAmplitude s χ =
    4*∏ j∈s,(if j.val∣q then (ramValue j:ℂ) else localValue j.val (χ (j.val:ZMod q))) := by
  have H : χ 2≠(2:ℂ) := by
    intro he
    have hu := χ.norm_le_one (2:ZMod q)
    rw [he] at hu;norm_num at hu
  have twoId : ((2:ℂ)-χ 2)^2*((1-χ 2/2)⁻¹)^2=4 := by
    have ha : (2:ℂ)-χ 2≠0 := sub_ne_zero.mpr H.symm
    rw [show (1:ℂ)-χ 2/2=(2-χ 2)/2 by ring]
    field_simp
    norm_num
  have C : correction χ two=0 := by simp [correction,two,ThetaDirichletEuler.factor]
  have numProd (f : ℕ → ℂ) : ∏ j∈numbers s,f j=f 2*∏ j∈s,f j.val := by
    erw [numbers,Finset.prod_image (s:=family s) (fun (i : Nat.Primes) _ j _ h => Subtype.ext h),family,prod_insert (two_out s),
      prod_image (fun _ _ _ _ h => prime_inj h)]
    rfl
  rw [finiteAmplitude,localProduct,numProd,partialCorrection,family,prod_insert (two_out s),
    C,add_zero,one_mul,prod_image (fun _ _ _ _ h => prime_inj h),mul_pow,←prod_pow]
  change (2-χ 2)^2*(∏ j∈s,(1+correction χ (prime j)))*
    (((1-χ 2/2)⁻¹)^2*∏ j∈s,((1-χ (j.val:ZMod q)/(j.val:ℂ))⁻¹)^2) = _
  rw [mul_mul_mul_comm,twoId,←prod_mul_distrib]
  congr 1
  exact prod_congr rfl (fun t h => each t χ)


theorem exact (s : Finset OddPrime) (χ : DirichletCharacter ℂ q) : finiteAmplitude s χ =
    (4*(scalar q s:ℂ))*∏ j∈free q s,localValue j.val (χ (j.val:ZMod q)) := by
  rw [mixed,prod_ite]
  simp [scalar,ram,free,mul_assoc]

theorem energy (q : ℕ) (s : Finset OddPrime) : finiteEnergy q s =
    (scalar q s)^2*ThetaFinitePhaseApproximation.blockEnergy (free q s) := by
  unfold finiteEnergy localEnergy scalar ram ThetaFinitePhaseApproximation.blockEnergy free
  rw [prod_ite,prod_pow]

#print axioms unit_local
#print axioms ramified_local
#print axioms exact
#print axioms energy
end
end Arxiv.«2501.03234».ThetaRamifiedEulerFactors
