import HosoyaBinaryAmplitudes
import Mathlib.FieldTheory.KummerPolynomial

/-! Every dilation of the binomial determined by the two Hosoya amplitudes is irreducible. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial AdjoinRoot HosoyaRadicalClasses
noncomputable section

private theorem irreducible_of_power_degrees {K : Type*} [Field K] {a : K} {n : ℕ}
    (hn : 0 < n) (degree : ∀ (z : K) (m : ℕ), z^n = a^m → n ∣ m) :
    Irreducible (X^n - C a) := by
  have hu : ¬IsUnit (X^n-C a) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hn, Nat.cast_eq_zero]
    exact hn.ne'
  obtain ⟨g, hg, dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu (X_pow_sub_C_ne_zero hn a)
  have root_eq := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ dvd (AdjoinRoot.eval₂_root g)
  rw [eval₂_sub,eval₂_pow,eval₂_C,eval₂_X,sub_eq_zero] at root_eq
  have norm_eq : (Algebra.norm K (AdjoinRoot.root g))^n = a^g.natDegree := by
    rw [← map_pow,root_eq,← AdjoinRoot.algebraMap_eq,Algebra.norm_algebraMap,
      (powerBasis hg.ne_zero).finrank,powerBasis_dim hg.ne_zero]
  have bound := Nat.le_of_dvd (natDegree_pos_iff_degree_pos.mpr <|
    Polynomial.degree_pos_of_irreducible hg) (degree _ _ norm_eq)
  exact (associated_of_dvd_of_natDegree_le dvd (X_pow_sub_C_ne_zero hn a)
    (by simpa only [natDegree_X_pow_sub_C] using bound)).irreducible hg

theorem amplitude_power_degrees (r n m : ℕ) (z : Golden)
    (h : z^n = (-(plusAmp r / minusAmp r))^m) : n ∣ m := by
  obtain ⟨f,na,nb,va,vb⟩ := place_eleven
  have eq := congrArg (fun w : Golden => (f w).valuation) h
  rw [neg_amplitude_ratio] at eq
  simp only [div_eq_mul_inv,map_mul,map_inv₀,map_pow,Padic.valuation_pow,
    Padic.valuation_mul nb (inv_ne_zero (pow_ne_zero _ na)),Padic.valuation_inv,
    Padic.valuation_pow,va,vb,mul_zero,neg_zero,add_zero,mul_neg_one] at eq
  exact_mod_cast (show (n:ℤ) ∣ m from ⟨-(f z).valuation,by rw [mul_neg,eq,neg_neg]⟩)

theorem irreducible_amplitude_binomials (r n : ℕ) (hn : 0<n) :
    Irreducible (X^n-C (-(plusAmp r / minusAmp r))) ∧
    Irreducible (X^n-C (-(minusAmp r / plusAmp r))) := by
  refine ⟨irreducible_of_power_degrees hn (fun z m => amplitude_power_degrees r n m z),?_⟩
  apply irreducible_of_power_degrees hn
  intro z m eq
  apply amplitude_power_degrees r n m z⁻¹
  simpa only [← inv_pow,inv_neg,inv_div] using congrArg Inv.inv eq

#print axioms irreducible_amplitude_binomials
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
