import HosoyaCommonBinomialSampling
import HosoyaBinomialFactorDescent

/-! Two recurrence factors of a nonvanishing binomial descend along a common stride. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem card_dvd_factorial {F : FrequencyAlgebra ℂ} {E : Finset ℂ}
    (inc : F.coeff.support⊆E) (ne : momentHom 0 F≠0) :
    F.coeff.support.card ∣ E.card.factorial := by
  apply Nat.dvd_factorial _ (card_le_card inc)
  apply card_pos.mpr
  apply Finsupp.support_nonempty_iff.mpr
  intro z
  have fz : F=0 := by ext x; simp [z]
  exact ne (by simp [fz])

theorem binomial_spectral_stride (ι : K →+* ℂ) (F G : FrequencyAlgebra ℂ)
    (f g : ℕ→K) {N : ℕ}
    (fv : ∀ n, N≤n → momentHom n F=ι (f n)) (gv : ∀ n, N≤n → momentHom n G=ι (g n))
    {u v A B : K} (up : u≠0) (vp : v≠0) (nonzero : ∀ n : ℕ, A*u^n+B*v^n≠0)
    (prod : ∀ n : ℕ, f n*g n=A*u^n+B*v^n) :
    ∃ L : ℕ, 0<L ∧ ∀ r : ℕ, 0<r → N≤r →
      (∃ H : FrequencyAlgebra K, ∀ n, momentHom n H=f (r+L*n)) ∧
      (∃ H : FrequencyAlgebra K, ∀ n, momentHom n H=g (r+L*n)) := by
  obtain ⟨D,dp,E,π,nz,inj,ratios,hu,hv,uv,supply⟩ := common_binomial_sampling ι up vp F G
  let T := E.card.factorial
  refine ⟨D*T,Nat.mul_pos dp E.card.factorial_pos,?_⟩
  intro r rp hr
  let F' := sampleSpectrum r D F
  let G' := sampleSpectrum r D G
  have ff (n : ℕ) : momentHom n F'=ι (f (r+D*n)) := (sample_moment F r D n).trans (fv _ (by omega))
  have gg (n : ℕ) : momentHom n G'=ι (g (r+D*n)) := (sample_moment G r D n).trans (gv _ (by omega))
  have sample (n : ℕ) : ι (A*u^(r+D*n)+B*v^(r+D*n)) =
      ι (A*u^r)*((ι u)^D)^n+ι (B*v^r)*((ι v)^D)^n := by
    simp only [map_add,map_mul,map_pow,pow_add,pow_mul]
    ring
  have pn (n : ℕ) : ι (A*u^r)*((ι u)^D)^n+ι (B*v^r)*((ι v)^D)^n ≠ 0 :=
    (sample n) ▸ (map_ne_zero ι).mpr (nonzero _)
  have p (n : ℕ) : ι (f (r+D*n))*ι (g (r+D*n)) =
      ι (A*u^r)*((ι u)^D)^n+ι (B*v^r)*((ι v)^D)^n := by
    rw [←map_mul,prod,sample]
  have ne : momentHom 0 F' * momentHom 0 G'≠0 := by rw [ff,gg,p]; exact pn 0
  obtain ⟨fs,gs,fg⟩ := supply r rp
  have out := binomial_factors_descend ι π E nz inj ratios F' G' fs gs fg hu hv uv pn
    (fun n => f (r+D*n)) (fun n => g (r+D*n)) ff gg p (T:=T) E.card.factorial_pos
    (card_dvd_factorial fs (left_ne_zero_of_mul ne)) (card_dvd_factorial gs (right_ne_zero_of_mul ne))
  simpa only [Nat.mul_assoc] using out

#print axioms binomial_spectral_stride
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
