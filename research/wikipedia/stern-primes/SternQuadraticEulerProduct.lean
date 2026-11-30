import SternSievePopulation

/-! # The quadratic Euler product over an arbitrary finite set of odd primes -/

open Finset Real CunninghamChain.BrunBlocks
namespace SternPrime.QuadraticSieve

noncomputable def correction (p : ℕ) : ℝ := if 3≤p then 1-1/((p:ℝ)-1)^2 else 1

theorem correction_bounds (p : ℕ) : 0≤correction p ∧ correction p≤1 := by
  unfold correction
  split_ifs with h
  · have pr : (3:ℝ)≤p := by exact_mod_cast h
    have sq : 1≤((p:ℝ)-1)^2 := by nlinarith only [sq_nonneg ((p:ℝ)-2),pr]
    exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) sq |>.trans_eq (by norm_num)),
      sub_le_self _ (by positivity)⟩
  · norm_num

theorem correction_exact (m : ℕ) :
    ∏ p ∈ range (m+3), correction p = ((m:ℝ)+2)/(2*((m:ℝ)+1)) := by
  induction m with
  | zero => norm_num [prod_range_succ,correction]
  | succ m ih =>
    rw [show m+1+3=(m+3)+1 by omega,prod_range_succ,ih]
    rw [correction,if_pos (by omega)]
    push_cast
    have h : (m:ℝ)+3-1≠0 := by linarith only [Nat.cast_nonneg (α:=ℝ) m]
    field_simp
    ring

theorem correction_product (P : Finset ℕ) (Z : ℕ) (bound : ∀ p∈P, p≤Z) :
    (1/2:ℝ) ≤ ∏ p∈P, correction p := by
  have sub : P ⊆ range (Z+3) := fun p hp => mem_range.mpr (by have := bound p hp; omega)
  have b := prod_le_prod_of_subset_of_le_one sub (fun p _ => (correction_bounds p).1)
    (fun p _ _ => (correction_bounds p).2)
  rw [correction_exact] at b
  apply le_trans _ b
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem local_product (q : ℕ) {p : ℕ} (hp : p.Prime) (hl : 4<p) :
    (1-(p:ℝ)⁻¹)^2*correction p ≤ 1-density (roots q) p := by
  have size : ((roots q p).card:ℝ) ≤ 2 := by exact_mod_cast at_most_two q hp (by omega)
  have pr : (4:ℝ)<p := by exact_mod_cast hl
  rw [correction,if_pos (by omega)]
  unfold density
  calc
    _ = 1-2/(p:ℝ) := by
      have h : (p:ℝ)-1 ≠ 0 := by linarith
      have pos : (p:ℝ) ≠ 0 := by linarith
      field_simp [h,pos]
      <;> ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right size (Nat.cast_nonneg p)) _

noncomputable def bandUnion (J : ℕ) : Finset ℕ := (univ : Finset (Fin J)).biUnion (fun i => band 4 i.val)

theorem union_properties {J p : ℕ} (h : p∈bandUnion J) : p.Prime ∧ 4<p ∧ p≤level 4 J := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp h
  obtain ⟨pr,lo,hi⟩ := mem_band.mp h
  exact ⟨pr,(scale_bounds i.val).2.2.trans_lt lo,
    hi.trans ((level_mono (H:=4) (by decide)) (Nat.succ_le_of_lt i.isLt))⟩

theorem band_product (q J : ℕ) :
    ((∏ p ∈ (level 4 J+1).primesBelow, (1-(p:ℝ)⁻¹))^2)/2 ≤ ∏ i : Fin J, localMass q i := by
  classical
  let P := bandUnion J
  have dis : (↑(univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint (fun i => band 4 i.val) :=
    fun i _ j _ h => band_disjoint (H:=4) (J:=J) (by decide) h
  have all : (∏ i : Fin J, localMass q i) = ∏ p∈P, (1-density (roots q) p) := by
    dsimp only [localMass,P,bandUnion]; rw [prod_biUnion dis]
  rw [all]
  have sub : P ⊆ (level 4 J+1).primesBelow := fun p hp =>
    Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (union_properties hp).2.2,(union_properties hp).1⟩
  have nn (p : ℕ) (h : p∈(level 4 J+1).primesBelow) : 0≤1-(p:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.prime_of_mem_primesBelow h).one_le))
  have compare := prod_le_prod_of_subset_of_le_one sub nn (fun p _ _ => sub_le_self _ (by positivity))
  have cc := correction_product P (level 4 J) (fun p hp => (union_properties hp).2.2)
  have b := prod_le_prod (s:=P) (fun p _ => mul_nonneg (sq_nonneg _) (correction_bounds p).1)
    (fun p hp => local_product q (union_properties hp).1 (union_properties hp).2.1)
  rw [prod_mul_distrib,Finset.prod_pow] at b
  refine le_trans ?_ b
  rw [div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_left₀ (prod_nonneg nn) compare 2) cc (by norm_num) (sq_nonneg _)

end SternPrime.QuadraticSieve

#print axioms SternPrime.QuadraticSieve.correction_bounds
#print axioms SternPrime.QuadraticSieve.correction_exact
#print axioms SternPrime.QuadraticSieve.correction_product
#print axioms SternPrime.QuadraticSieve.local_product
#print axioms SternPrime.QuadraticSieve.union_properties
#print axioms SternPrime.QuadraticSieve.band_product
