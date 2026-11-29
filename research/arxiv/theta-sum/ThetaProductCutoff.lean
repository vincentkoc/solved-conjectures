import ThetaConductorFactorProduct
import ThetaShiftedEulerSeries
import ThetaSmoothEulerApproximation
import ThetaUniformCorrectionProduct

/-! A rectangular prime cutoff, including the exact cancellation of the local factor at two. -/
namespace Arxiv.«2501.03234».ThetaProductCutoff
open Finset Filter DirichletCharacter ThetaConductorFactorProduct ThetaSmoothEulerApproximation
open ThetaUniformCorrectionProduct ThetaDirichletEuler ThetaShiftedEulerSeries
noncomputable section

def prime (j : OddPrime) : Nat.Primes := ⟨j.val,j.property.1⟩
def two : Nat.Primes := ⟨2,Nat.prime_two⟩
def family (s : Finset OddPrime) := insert two (s.image prime)
def numbers (s : Finset OddPrime) := (family s).image Subtype.val
theorem prime_inj : Function.Injective prime := fun _ _ h => Subtype.ext (congrArg (fun j : Nat.Primes => j.val) h)
theorem two_out (s : Finset OddPrime) : two∉s.image prime := by
  rintro h
  obtain ⟨t,_,e⟩ := mem_image.mp h
  have := congrArg Subtype.val e
  change t.val=2 at this
  have := t.property.2;omega

theorem cofinal : Tendsto family atTop atTop := by
  classical
  apply Monotone.tendsto_atTop_finset (fun _ _ h => insert_subset_insert two (image_subset_image h))
  intro j
  by_cases h : j=two
  · exact ⟨∅,h ▸ mem_insert_self ..⟩
  · have hj : j.val≠2 := fun e => h (Subtype.ext e)
    let o : OddPrime := ⟨j.val,j.property,by have := j.property.two_le;omega⟩
    exact ⟨{o},mem_insert_of_mem (mem_image.mpr ⟨o,mem_singleton_self _,Subtype.ext rfl⟩)⟩

theorem primes (s : Finset OddPrime) : ∀ i∈numbers s,i.Prime := by
  rintro i hi
  obtain ⟨t,_,rfl⟩ := mem_image.mp hi
  exact t.property

theorem covers (M : ℕ) : ∀ᶠ s : Finset OddPrime in atTop,∀ n∈Ico 1 M,n.primeFactors⊆numbers s := by
  rw [eventually_all_finset]
  intro n hn
  apply (eventually_all_finset n.primeFactors).mpr
  intro j hj
  let t : Nat.Primes := ⟨j,Nat.prime_of_mem_primeFactors hj⟩
  filter_upwards [cofinal.eventually_ge_atTop {t}] with s h
  exact mem_image.mpr ⟨t,h (mem_singleton_self _),rfl⟩

variable {p : ℕ} [Fact p.Prime]

def finiteAmplitude (s : Finset OddPrime) (χ : DirichletCharacter ℂ p) :=
  (2-χ 2)^2*partialCorrection (family s) χ*partialEuler (numbers s) χ^2

theorem unit {t : ℕ} (ht : t.Prime) (h : t<p) (χ : DirichletCharacter ℂ p) :
    ‖χ (t:ZMod p)‖=1 := by
  have nd : ¬t∣p := fun hd => ((Nat.dvd_prime Fact.out).mp hd).elim ht.ne_one h.ne
  exact χ.unit_norm_eq_one (ZMod.unitOfCoprime t (ht.coprime_iff_not_dvd.mpr nd))

theorem local_eq (t : OddPrime) (h : t.val<p) (χ : DirichletCharacter ℂ p) :
    (1+correction χ (prime t))*((1-χ (t.val:ZMod p)/(t.val:ℂ))⁻¹)^2 =
      localValue t.val (χ (t.val:ZMod p)) := by
  have hn : t.val≠2 := by have := t.property.2;omega
  have nd : ¬t.val∣p := fun hd => ((Nat.dvd_prime Fact.out).mp hd).elim t.property.1.ne_one h.ne
  have hz : χ (t.val:ZMod p)≠0 := norm_pos_iff.mp (by rw [unit t.property.1 h χ];norm_num)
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

theorem exact (s : Finset OddPrime) : ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    ∀ χ : DirichletCharacter ℂ p,finiteAmplitude s χ =
      4*∏ j∈s,localValue j.val (χ (j.val:ZMod p)) := by
  filter_upwards [eventually_gt_atTop (2+∑ t∈s,t.val)] with p hp
  intro inst χ
  have ht (t) (h : t∈s) : t.val<p := by
    have E := single_le_sum (f:=fun j : OddPrime => j.val) (fun _ _ => Nat.zero_le _) h;omega
  have H : χ 2≠(2:ℂ) := by
    intro he
    have hu := χ.norm_le_one (2:ZMod p)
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
  rw [finiteAmplitude,partialEuler,numProd,partialCorrection,family,prod_insert (two_out s),
    C,add_zero,one_mul,prod_image (fun _ _ _ _ h => prime_inj h),mul_pow,←prod_pow]
  change (2-χ 2)^2*(∏ j∈s,(1+correction χ (prime j)))*
    (((1-χ 2/2)⁻¹)^2*∏ j∈s,((1-χ (j.val:ZMod p)/(j.val:ℂ))⁻¹)^2) = _
  rw [mul_mul_mul_comm,twoId,←prod_mul_distrib]
  congr 1
  exact prod_congr rfl (fun t h => local_eq t (ht t h) χ)

#print axioms cofinal
#print axioms local_eq
#print axioms exact
end
end Arxiv.«2501.03234».ThetaProductCutoff
