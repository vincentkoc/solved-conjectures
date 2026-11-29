import ThetaArbitraryPeriodPowers
import ThetaOddDivisorDeficit
import ThetaConductorMoment
import ThetaFullVarianceTail

/-! Uniform upper bound for the optimal mean-square prediction error at an arbitrary modulus. -/
namespace Arxiv.«2501.03234».ThetaPeriodDeficitUpper
open Finset Filter Topology ThetaNaturalPrimeMeans ThetaFiniteProjection ThetaLevelCoefficients
open ThetaSpectralVariance ThetaArbitraryPeriodPowers ThetaOddDivisorDeficit
noncomputable section

theorem divisors {m : ℕ} [NeZero m] (s : Finset ℕ) (hs : ∀ n∈s,Odd n ∧ ¬n∣m) :
    ∑ n∈s,weight n≤12*gap m := by
  let P := s.biUnion Nat.primeFactors
  have hp (p : ℕ) (h : p∈P) : p.Prime ∧ Odd p := by
    obtain ⟨n,hn,hd⟩ := mem_biUnion.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hd,(hs n hn).1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hd)⟩
  have single (p : ℕ) (h : p∈P) : (first m p).primeFactors={p} :=
    Nat.primeFactors_prime_pow (by omega : m.factorization p+1≠0) (hp p h).1
  have hi : Set.InjOn (first m) P := by
    intro p h q h' e
    have he := congrArg Nat.primeFactors e
    rwa [single p h,single q h',Finset.singleton_inj] at he
  have hmiss : ∀ d∈P.image (first m),Odd d ∧ ¬d∣m := by
    intro d hd;obtain ⟨p,hp',rfl⟩ := mem_image.mp hd
    exact ⟨(hp p hp').2.pow,missing (hp p hp').1 (NeZero.pos m)⟩
  have H := finite_le (P.image (first m)) hmiss
  rw [sum_image hi] at H
  apply (finite (NeZero.pos m) s (fun n hn => ⟨(hs n hn).1.pos,(hs n hn).2⟩)).trans
  exact mul_le_mul_of_nonneg_left (by simpa only [w,one_div] using H) (by norm_num)

theorem original {V : ℝ} (hV : Tendsto (primeMean (fun p => (centered p)^2)) atTop (𝓝 V))
    (hAP : ProgressionMangoldt) (m : ℕ) [NeZero m] :
    V-energy m≤898560*gap m := by
  classical
  apply le_of_tendsto (ThetaFullVarianceTail.missing_mass hV hAP m)
  apply Eventually.of_forall;intro s
  let t := s.filter (fun u : Mode => Odd u.modulus ∧ ¬u.modulus∣m)
  let c := t.image Mode.modulus
  have hq (q : ℕ) (hq : q∈c) : Odd q ∧ ¬q∣m := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq;exact (mem_filter.mp hu).2
  have he : ∑ u∈s,(if u.modulus∣m then 0 else u.mass)=∑ u∈t,u.mass := by
    dsimp [t];rw [sum_filter];apply sum_congr rfl;intro u _
    by_cases hd : u.modulus∣m <;> by_cases ho : Odd u.modulus <;> simp [hd,ho]
    have hχ : ¬Odd u.character.conductor := by rwa [show u.character.conductor=u.modulus from u.primitive]
    simp [Mode.mass,value,hχ]
  rw [he]
  have hH : ThetaLValueMoment.H^3≤64 :=
    (pow_le_pow_left₀ (tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) ThetaLValueMoment.H_bound 3).trans_eq (by norm_num)
  calc _ = ∑ q∈c,∑ u∈t with u.modulus=q,u.mass :=
          (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem Mode.modulus hi) Mode.mass).symm
       _ ≤ ∑ q∈c,74880*weight q := by
          apply sum_le_sum;intro q hqc
          have h₀ := (hq q hqc).1.pos
          have h₁ : q≠1 := fun he => (hq q hqc).2 (he ▸ one_dvd m)
          apply (ThetaConductorMoment.level (t.filter (fun u => u.modulus=q)) (by omega : 1<q)
            (fun _ hu => (mem_filter.mp hu).2) hAP).trans
          unfold weight;rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by linarith only [hH]) (by positivity)
       _ ≤ _ := by
          rw [←mul_sum]
          exact (mul_le_mul_of_nonneg_left (divisors c hq) (by norm_num : (0:ℝ)≤74880)).trans_eq (by ring)

#print axioms divisors
#print axioms original
end
end Arxiv.«2501.03234».ThetaPeriodDeficitUpper
