import HosoyaHankelFrequencyProduct

/-! Descent of the frequencies and amplitudes of a rational-valued exponential sum. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Matrix Finset
noncomputable section
variable {K L : Type*} [Field K] [Field L]

theorem frequency_powers_in_range (ι : K →+* L) {k : ℕ} (a c : Fin k → L)
    (inj : Function.Injective a) (nz : ∀ i, a i≠0) (active : ∀ i, c i≠0)
    (ratios : ∀ i j, ∃ z : K, ι z=a i/a j) (f : ℕ → K)
    (eq : ∀ n, ι (f n)=∑ i, c i*a i^n) : ∀ i, ∃ z : K, ι z=a i^k := by
  classical
  obtain ⟨v,hv⟩ := product_frequencies_in_range ι a c inj active f eq
  intro i
  choose r hr using ratios i
  refine ⟨v*∏ j,r j,?_⟩
  rw [map_mul,map_prod,hv]
  simp_rw [hr]
  rw [←prod_mul_distrib]
  calc
    _ = ∏ _j : Fin k, a i := prod_congr rfl (fun j _ => by field_simp [nz j])
    _ = _ := by simp

private theorem vUnit {k : ℕ} {E : Type*} [Field E] (v : Fin k → E) (hi : Function.Injective v) :
      IsUnit (vandermonde v) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hi))

theorem amplitudes_in_range (ι : K →+* L) {k : ℕ} (a : Fin k → K) (c : Fin k → L)
    (inj : Function.Injective a) (f : ℕ → K)
    (eq : ∀ n, ι (f n)=∑ i, c i*(ι (a i))^n) : ∃ b : Fin k → K, ∀ i, ι (b i)=c i := by
  classical
  obtain ⟨b,hb⟩ := (vecMul_surjective_iff_isUnit.mpr (vUnit a inj)) (fun n : Fin k => f n)
  refine ⟨b,?_⟩
  have same : (fun i => ι (b i)) = c := by
    apply vecMul_injective_iff_isUnit.mpr (vUnit (ι ∘ a) (ι.injective.comp inj))
    ext n
    have val := congrArg ι (congrFun hb n)
    simpa only [vecMul,dotProduct,vandermonde_apply,map_sum,map_mul,map_pow,eq,Function.comp_apply] using val
  exact congrFun same

#print axioms frequency_powers_in_range
#print axioms amplitudes_in_range
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
