import CunninghamPrimeJointCharacteristic

/-! Weak convergence of the empirical joint law of normalized factor
counts to the standard Gaussian on the finite Euclidean coordinate space. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Real Topology PrivateFactors PrimeSeedSieve MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace
noncomputable section
variable {ι : Type*} [Fintype ι]

def observation (b exclusive : ι→Bool) (i : ι→ℕ) (H x p : ℕ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j => (factorCount (exclusive j) H (b j) (i j) p-loglogN x)/scale x)

private def lawAt (b exclusive : ι→Bool) (i : ι→ℕ) (H x : ℕ) (hx : 2≤x) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  letI : Nonempty x.primesLE := ⟨⟨2,Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩⟩⟩
  let law := (PMF.uniformOfFintype x.primesLE).map (fun p : x.primesLE => observation b exclusive i H x p)
  ⟨law.toMeasure,inferInstance⟩

def empiricalLaw (b exclusive : ι→Bool) (i : ι→ℕ) (H x : ℕ) :=
  lawAt b exclusive i H (max 2 x) (le_max_left _ _)

theorem empirical_charFun (b exclusive : ι→Bool) (i : ι→ℕ) (H x : ℕ) (hx : 2≤x) (t : EuclideanSpace ℝ ι) :
    charFun (empiricalLaw b exclusive i H x) t=seedCF (fun j => t j) b exclusive i H x := by
  let _ : Nonempty x.primesLE := ⟨⟨2,Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩⟩⟩
  let f (p : x.primesLE) := observation b exclusive i H x p
  let m := PMF.uniformOfFintype x.primesLE
  have meas : Measurable f := measurable_of_countable _
  have law : (empiricalLaw b exclusive i H x : Measure (EuclideanSpace ℝ ι))=(m.map f).toMeasure := by
    simp only [empiricalLaw,max_eq_right hx]
    rfl
  rw [law]
  rw [←PMF.toMeasure_map f m meas,charFun_apply,integral_map meas.aemeasurable (by fun_prop),
    m.integral_eq_tsum _ Integrable.of_finite,tsum_fintype,seedCF,transform]
  apply sum_congr rfl
  intro p _
  have inner_eq : inner ℝ (f p) t=projection (fun j => t j) b exclusive i H x p/scale x := by
    rw [PiLp.inner_apply,projection,sum_div]
    apply sum_congr rfl
    intro j _
    change inner ℝ ((factorCount (exclusive j) H (b j) (i j) p-loglogN x)/scale x) (t j)=_
    rw [real_inner_comm,Real.inner_apply]
    ring
  simp only [m,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Fintype.card_coe,Nat.primesLE_card_eq_primeCounting,Complex.real_smul,inner_eq,phase,seedWeight]
  rw [mul_comm _ Complex.I]

def standardLaw (ι : Type*) [Fintype ι] : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨stdGaussian (EuclideanSpace ℝ ι),inferInstance⟩

theorem joint_gaussian_of_bv (tay : ImaginaryTaylor) (bv : BombieriVinogradov) (b exclusive : ι→Bool)
    (i : ι→ℕ) (H : ℕ) (hi : ∀ j,i j∈Icc 1 H) (apart : Function.Injective (fun j => (b j,i j))) :
    Tendsto (empiricalLaw b exclusive i H) atTop (𝓝 (standardLaw ι)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto _ _ (𝓝 (charFun (stdGaussian (EuclideanSpace ℝ ι)) t))
  rw [charFun_stdGaussian,show (-(‖t‖:ℂ)^2/2) = ((-(∑ j,(t j)^2)/2:ℝ):ℂ) by
    rw [←EuclideanSpace.real_norm_sq_eq];push_cast;ring,←Complex.ofReal_exp]
  apply (prime_cf_limit_of_bv tay bv (fun j => t j) b exclusive i H hi apart).congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact (empirical_charFun b exclusive i H x hx t).symm

#print axioms empirical_charFun
#print axioms joint_gaussian_of_bv
end
end CunninghamChain.OrbitMoments
