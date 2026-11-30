import Green53BlockedProjectionCounts
import Green53SectionWordProbability
import Green53HammingBallTilt

/-! # The joint probability and its explicit base-two exponent -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
  Green53CriticalPairCodimension Green53ThreeZeroHammingWindow Green53GrowingRadiusCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical
local notation "F" => ZMod 2
noncomputable local instance (n d : ℕ) : Fintype (Cube n→ₗ[F] Cube d) :=
  Fintype.ofInjective (fun Q : Cube n→ₗ[F] Cube d => (Q : Cube n→Cube d)) DFunLike.coe_injective

theorem projection_trials {K n d s : ℕ} {C : ℝ} (nonneg : 0≤C)
    (h : ∀ (Q : Cube n→ₗ[F] Cube d),Function.Surjective Q →
      mass (fun g : Frame n => ∃ w,w∉(s-1) • column_alphabet Q g)≤C) :
    fail_share K n (fun b => word_coverage b d s)≤2^(d*n)*C^K := by
  classical
  let U := univ.filter fun Q : Cube n→ₗ[F] Cube d => Function.Surjective Q
  let P (Q : Cube n→ₗ[F] Cube d) (g : Frame n) := ∃ w,w∉(s-1) • column_alphabet Q g
  rw [failure_mass]
  have sub := mass_cover U (fun b : Fin K→Frame n => ¬word_coverage b d s)
    (fun Q b => ∀ i,P Q (b i)) (by
      intro b hb
      unfold word_coverage at hb; push_neg at hb
      obtain ⟨Q,onto,small⟩ := hb
      exact ⟨Q,mem_filter.mpr ⟨mem_univ _,onto⟩,small⟩)
  have single (Q) (hQ : Q∈U) :
      mass (fun b : Fin K→Frame n => ∀ i,P Q (b i))≤C^K := by
    rw [mass_trials,Fintype.card_fin]
    exact pow_le_pow_left₀ (mass_nonneg _) (h Q (mem_filter.mp hQ).2) K
  have count : (U.card:ℝ)≤(2:ℝ)^(d*n) := by
    rw [pow_mul]; exact_mod_cast U.card_le_univ.trans (quotient_count n d)
  apply (sub.trans (sum_le_sum single)).trans
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right count (pow_nonneg nonneg K)

theorem relation_trials {K n d s t a : ℕ} (hs : 1≤ s) (pos : 0<t) (rate : d-s≤a*t) :
    fail_share K n (fun b => word_coverage b d s) ≤
      (2:ℝ)^(d*n)*((4*2^(d*d))*(ball_fraction s (2*t))^(n-(2^a+1)*t))^K :=
  projection_trials (mul_nonneg (by positivity) (pow_nonneg (mass_nonneg _) _))
    (fun Q onto => blocked_projection hs pos rate Q onto)

theorem binary_budget {K n d s t a b u : ℕ} (hs : 1≤ s) (pos : 0<t) (rate : d-s≤a*t)
    (ball : ball_fraction s (2*t)≤(2:ℝ)^u/2^s)
    (headroom : d+1+K*(u+2*b)≤K*s) (coordinates : 2+d*d≤b*n)
    (cost : s*((2^a+1)*t)≤b*n) (space : (2^a+1)*t≤n) :
    fail_share K n (fun x => word_coverage x d s)≤(1/2:ℝ)^n := by
  let M := (2^a+1)*t
  have bnd := pow_le_pow_left₀ (mass_nonneg _) ball (n-M)
  have mult := pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤(4:ℝ)*2^(d*d)) (pow_nonneg (mass_nonneg _) _))
    (mul_le_mul_of_nonneg_left bnd (show 0≤(4:ℝ)*2^(d*d) by positivity)) K
  apply ((relation_trials hs pos rate).trans (mul_le_mul_of_nonneg_left mult (by positivity))).trans
  have exponent : d*n+(2+d*d)*K+u*(n-M)*K+n≤ s*(n-M)*K := by
    have eqn : n-M+M=n := Nat.sub_add_cancel space
    have k₁ := Nat.mul_le_mul_right n headroom
    have k₂ := Nat.mul_le_mul_right K coordinates
    have k₃ := Nat.mul_le_mul_right K cost
    have k₄ := Nat.mul_le_mul_left (u*K) (Nat.sub_le n M)
    have eq := congrArg (fun z => s*z*K) eqn
    change s*M*K≤b*n*K at k₃
    nlinarith only [k₁,k₂,k₃,k₄,eq]
  rw [show (4:ℝ)*2^(d*d)=2^(2+d*d) by rw [pow_add]; norm_num]
  calc
    _ = (2:ℝ)^(d*n+(2+d*d)*K+u*(n-M)*K)/2^(s*(n-M)*K) := by
      simp only [pow_add,pow_mul,mul_pow,div_pow]; ring
    _ ≤ _ := by
      rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) exponent

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.projection_trials
#print axioms Green53SyndromeRelationSampling.relation_trials
#print axioms Green53SyndromeRelationSampling.binary_budget
