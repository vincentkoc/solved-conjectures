import Green51SamplingRatioBound
import Green51RootedMissingSums

/-! # A uniform factorial bound on the largest nonzero representation count -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51UniformSliceSpectrum Green51BalancedOmissions
open Green51SlicePoissonHistogram
namespace Green51RootedSumsetInfluence
open scoped Classical

noncomputable def large_row {n : ℕ} (s r : ℕ) (z : Cube n) :=
  (slice n s).filter fun A => r≤(representatives A z).card/2

noncomputable def irregular_slice (n s D : ℕ) := (slice n s).filter fun A => ¬row_cap A D

theorem single_row_tail {n s r : ℕ} (sub : s≤2^n) (small : 2*r≤ s) {z : Cube n} (nz : z≠0) :
    ((large_row s r z).card:ℝ)/((2^n).choose s:ℝ) ≤
      ((s:ℝ)^2/(2*(2:ℝ)^n))^r/(r.factorial:ℝ) := by
  classical
  let N := Fintype.card (Cube n)
  have order : N=2^n := by simp [N,Cube,Fintype.card_pi]
  have ro : s≤N := by rwa [order]
  have e := slice_event_mean (n:=n) (s:=s) (fun A => r≤(representatives A z).card/2)
  change _=((large_row s r z).card:ℝ)/(N.choose s:ℝ) at e
  rw [order] at e
  rw [←e]
  have cmp : event_mean (fun A : ↥(slice n s) => r≤(representatives A.val z).card/2) ≤
      finite_mean (fun A : ↥(slice n s) => (((representatives A.val z).card/2).choose r:ℝ)) := by
    unfold event_mean finite_mean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro A _
    split_ifs with h
    · exact_mod_cast Nat.choose_pos h
    · positivity
  apply cmp.trans
  rw [direction_moment nz ro r small]
  have b := poisson_moment_bound ro small (show 0<N by rw [order];positivity)
  simpa [N,Cube,Fintype.card_pi] using b

theorem cap_probability {n s r K : ℕ} (sub : s≤2^n) (small : 2*r≤ s)
    (mass : s^2≤2*K*2^n) :
    ((irregular_slice n s (2*r)).card:ℝ)/((2^n).choose s:ℝ) ≤
      (2:ℝ)^n*((2*K:ℝ)^(2*K)/(2:ℝ)^r) := by
  classical
  let Z := (univ : Finset (Cube n)).erase 0
  have incl : irregular_slice n s (2*r) ⊆ Z.biUnion (large_row s r) := by
    intro A hA
    obtain ⟨mem,fail⟩ := mem_filter.mp hA
    change ¬∀ z : Cube n,z≠0 → (representatives A z).card≤2*r at fail
    push_neg at fail
    obtain ⟨z,nz,rich⟩ := fail
    exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨nz,mem_univ _⟩,mem_filter.mpr ⟨mem,by omega⟩⟩
  let den : ℝ := (2^n).choose s
  have budget : (s:ℝ)^2/(2*(2:ℝ)^n) ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using mass : s^2≤ K*(2*2^n))
  have fac : (K:ℝ)^r/(r.factorial:ℝ) ≤ (2*K:ℝ)^(2*K)/(2:ℝ)^r := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),←mul_pow,mul_comm (K:ℝ) 2]
    exact_mod_cast factorial_tail K r
  have row (z) (hz : z∈Z) : ((large_row s r z).card:ℝ)/den ≤ (2*K:ℝ)^(2*K)/(2:ℝ)^r :=
    (single_row_tail sub small (mem_erase.mp hz).1).trans ((div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) budget r) (by positivity)).trans fac)
  have cnt := (card_le_card incl).trans (card_biUnion_le ..)
  have zc : Z.card≤2^n := (card_le_univ _).trans_eq (by simp [Cube,Fintype.card_pi])
  calc _ ≤ (∑ z∈Z,((large_row s r z).card:ℝ))/den := by
             apply div_le_div_of_nonneg_right _ (by positivity)
             exact_mod_cast cnt
       _ = _ := sum_div ..
       _ ≤ ∑ _z∈Z,(2*K:ℝ)^(2*K)/(2:ℝ)^r := sum_le_sum row
       _ ≤ _ := by simp only [sum_const,nsmul_eq_mul];gcongr;exact_mod_cast zc

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.large_row
#print axioms Green51RootedSumsetInfluence.irregular_slice
#print axioms Green51RootedSumsetInfluence.single_row_tail
#print axioms Green51RootedSumsetInfluence.cap_probability
