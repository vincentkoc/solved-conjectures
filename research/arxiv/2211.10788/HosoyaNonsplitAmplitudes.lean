import HosoyaSpectralGeometric

/-! Repeated characteristic roots contribute no polynomial amplitudes in a
factorization of a nowhere-zero two-frequency sequence with constant amplitudes. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def frequencySpecialization (n : ℕ) : FrequencyAlgebra K →+* K[X] :=
  MonoidAlgebra.liftNCRingHom (RingHom.id _) (C.toMonoidHom.comp (powMonoidHom n))
    (fun _ _ => Commute.all ..)

omit [CharZero K] in
private theorem evaluated_specialization (F : FrequencyAlgebra K) (n : ℕ) (t : K) :
    (frequencySpecialization n F).eval t =
      ∑ x ∈ F.coeff.support, x^n*(F.coeff x).eval t := by
  conv_lhs => rw [←F.sum_coeff_single]
  simp only [Finsupp.sum,map_sum,eval_finsetSum,frequencySpecialization,
    MonoidAlgebra.liftNCRingHom_single,RingHom.id_apply,MonoidHom.comp_apply,
    RingHom.toMonoidHom_eq_coe,powMonoidHom_apply,eval_mul]
  simp [mul_comm]

private theorem amplitudes_of_units (F : FrequencyAlgebra K)
    (unit : ∀ n : ℕ, IsUnit (frequencySpecialization n F)) {x : K} (hx : x≠0) :
    F.coeff x = C ((F.coeff x).eval 0) := by
  classical
  by_cases mem : x ∈ F.coeff.support
  · apply sub_eq_zero.mp
    apply polynomial_coefficient (s:=F.coeff.support) (p:=fun y => F.coeff y-C ((F.coeff y).eval 0)) _ mem hx
    intro n
    obtain ⟨c,_,eq⟩ := Polynomial.isUnit_iff.mp (unit n)
    have val : (frequencySpecialization n F).eval (n:K) = (frequencySpecialization n F).eval 0 := by
      simp [←eq]
    simpa only [eval_sub,eval_C,mul_sub,sum_sub_distrib,sub_eq_zero] using
      (show (∑ y ∈ F.coeff.support, y^n*((F.coeff y).eval (n:K))) -
        (∑ y ∈ F.coeff.support, y^n*((F.coeff y).eval 0))=0 from
          sub_eq_zero.mpr (by simpa only [evaluated_specialization] using val))
  · simp [Finsupp.notMem_support_iff.mp mem]

theorem constant_amplitudes_of_binomial_product (F G : FrequencyAlgebra K) {u v A B : K}
    (nonzero : ∀ n : ℕ, A*u^n+B*v^n≠0)
    (prod : F*G=MonoidAlgebra.single u (C A)+MonoidAlgebra.single v (C B)) :
    ∀ x : K, x≠0 → F.coeff x=C ((F.coeff x).eval 0) ∧
      G.coeff x=C ((G.coeff x).eval 0) := by
  have units (n : ℕ) : IsUnit (frequencySpecialization n F * frequencySpecialization n G) := by
    rw [←map_mul,prod,map_add]
    simpa [frequencySpecialization] using (isUnit_iff_ne_zero.mpr (nonzero n)).map C
  intro x hx
  exact ⟨amplitudes_of_units _ (fun n => isUnit_of_mul_isUnit_left (units n)) hx,
    amplitudes_of_units _ (fun n => isUnit_of_mul_isUnit_right (units n)) hx⟩

#print axioms constant_amplitudes_of_binomial_product
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
