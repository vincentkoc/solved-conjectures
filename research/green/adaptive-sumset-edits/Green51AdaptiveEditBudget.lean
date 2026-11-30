import Green51EditedSumsetCardinality
import Green51InfluenceErrorRate

/-! # Simultaneous finite edit estimates at the observed missing fraction -/

open scoped Pointwise

open Finset Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

noncomputable def missing_density {n : ℕ} (A : Finset (Cube n)) : ℝ := ((A+A)ᶜ.card:ℝ)/(2:ℝ)^n

noncomputable def edit_deviation {n : ℕ} (A C : Finset (Cube n)) (p : ℝ) :=
  |((C+C).card:ℝ)-(A+A).card-((C.card:ℝ)-A.card)*A.card*p|

noncomputable def reliable_failures (n s : ℕ) :=
  irregular_slice n s (2*(4*n)) ∪ sample_outliers n s (3*s/n)

theorem finite_confidence {n s K : ℕ} (pos : 0<n) (big : 1296*n^5≤ s) (room : s≤2^n)
    (mass : s^2≤2*K*2^n) (sparse : n*s≤2^n) :
    ((reliable_failures n s).card:ℝ)/((2^n).choose s:ℝ) ≤ (2*(2*K:ℝ)^(2*K)+2)/((2:ℝ)^n)^2 := by
  let N : ℝ := 2^n
  have np : 0<N := by dsimp [N];positivity
  have n1 : 1≤N := by dsimp [N];exact one_le_pow₀ (by norm_num)
  have s8 : 2*(4*n)≤ s := by have h:=Nat.le_self_pow (by decide : 5≠0) n;omega
  have bad := cap_probability (r:=4*n) room s8 mass
  have a := finite_rate pos big room mass sparse
  have pow : (2:ℝ)^(4*n)=N^4 := by dsimp [N];rw [←pow_mul,mul_comm]
  rw [pow] at bad
  have c : ((reliable_failures n s).card:ℝ) ≤ (irregular_slice n s (2*(4*n))).card+
      ((sample_outliers n s (3*s/n)).card:ℝ) := by
    unfold reliable_failures
    exact_mod_cast card_union_le (irregular_slice n s (2*(4*n))) (sample_outliers n s (3*s/n))
  refine (div_le_div_of_nonneg_right c (show (0:ℝ)≤((2^n).choose s:ℝ) by positivity)).trans ?_
  rw [add_div]
  unfold edit_fraction at a
  apply (add_le_add bad a).trans
  change N*((2*K:ℝ)^(2*K)/N^4)+((2*K:ℝ)^(2*K)+2)/N^2 ≤ (2*(2*K:ℝ)^(2*K)+2)/N^2
  field_simp [np.ne']
  have h := mul_le_mul_of_nonneg_left n1 (show 0≤(2*K:ℝ)^(2*K) by positivity)
  nlinarith only [h,mul_le_mul_of_nonneg_left h np.le,mul_le_mul_of_nonneg_left h (sq_nonneg N)]

theorem observed_edit_error {n s : ℕ} (A C : Finset (Cube n)) (sz : A.card=s)
    (ok : A∉reliable_failures n s) :
    edit_deviation A C (missing_density A) ≤ (edit_distance A C:ℝ)*(3*s/n)+2*(8*n+1:ℝ)*(edit_distance A C:ℝ)^2 := by
  classical
  have mem : A∈slice n s := mem_powersetCard.mpr ⟨subset_univ _,sz⟩
  have cap : row_cap A (2*(4*n)) := by
    by_contra bad
    exact ok (mem_union_left _ (mem_filter.mpr ⟨mem,bad⟩))
  have err (x : Cube n) : |(influence A x:ℝ)-s*missing_density A| ≤ 3*s/n := by
    by_contra! bad
    apply ok
    apply mem_union_right
    refine mem_filter.mpr ⟨mem,x,?_⟩
    simpa only [missing_density,←mul_div_assoc] using bad
  have raw := signed_edit_error A C cap err
  unfold edit_deviation
  rw [←sz] at raw
  push_cast at raw
  rw [←sz]
  convert raw using 2 <;> ring

theorem card_gap {n : ℕ} (A C : Finset (Cube n)) : |(C.card:ℝ)-A.card| ≤ edit_distance A C := by
  have a := card_sdiff_add_card_inter A C
  have c := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at c
  unfold edit_distance
  rw [Nat.cast_add,abs_le]
  have e₁ : ((A\C).card:ℝ)+(A∩C).card=A.card := by exact_mod_cast a
  have e₂ : ((C\A).card:ℝ)+(A∩C).card=C.card := by exact_mod_cast c
  constructor <;> linarith only [e₁,e₂,show (0:ℝ)≤(A\C).card by positivity,show (0:ℝ)≤(C\A).card by positivity]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.missing_density
#print axioms Green51RootedSumsetInfluence.edit_deviation
#print axioms Green51RootedSumsetInfluence.reliable_failures
#print axioms Green51RootedSumsetInfluence.finite_confidence
#print axioms Green51RootedSumsetInfluence.observed_edit_error
#print axioms Green51RootedSumsetInfluence.card_gap
