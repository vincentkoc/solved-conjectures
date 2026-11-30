import NearSquarePrimeSieve
import ThetaPrimeProgressions

/-! # The original prime inputs have ordinary density zero -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity
open Arxiv.«2501.03234».ThetaPrimeProgressions

theorem split_reciprocal_limit :
    Tendsto (fun K => ∑ p ∈ splitBelow K, (p:ℝ)⁻¹) atTop atTop := by
  let test := fun n : ℕ => (n:ZMod 4)=1
  have hn : ¬ Summable (primeRecip test) := residue_primeRecip_diverges (a := (1:ZMod 4)) isUnit_one
  have hpos (n : ℕ) : 0 ≤ primeRecip test n := by
    classical unfold primeRecip; split_ifs <;> positivity
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hpos).mp hn
  have hs (n : ℕ) : test n ↔ n%4=1 := by
    change (n : ZMod 4) = ((1:ℕ):ZMod 4) ↔ _
    rw [ZMod.natCast_eq_natCast_iff]
    rfl
  have eq (K : ℕ) :
      ∑ n ∈ range (K+1), primeRecip test n = ∑ p ∈ splitBelow K, (p:ℝ)⁻¹ := by
    classical
    let F := (range (K+1)).filter fun n => n.Prime ∧ test n
    let lift (n : ℕ) (hn : n ∈ F) : Nat.Primes := ⟨n,(mem_filter.mp hn).2.1⟩
    calc
      _ = ∑ n ∈ F, (n:ℝ)⁻¹ := by
        rw [show F = _ from rfl,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        by_cases h : n.Prime ∧ test n <;> simp [primeRecip,h]
      _ = _ := by
        apply Finset.sum_bij (fun n hn => lift n hn)
        · intro n hn
          obtain ⟨hm,hp,ht⟩ := mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨(mem_cutoff _ _).mpr (Nat.lt_succ_iff.mp (mem_range.mp hm)),(hs n).mp ht⟩
        · intro n hn m hm h
          exact congrArg Subtype.val h
        · intro p hp
          obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hp
          refine ⟨p.val,?_,?_⟩
          · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((mem_cutoff _ _).mp hm)),
              p.prop,(hs _).mpr ht⟩
          · exact Subtype.ext rfl
        · intro n hn
          rfl
  exact (ht.comp (tendsto_add_atTop_nat 1)).congr eq

theorem prime_sieve_mass_zero :
    Tendsto (fun K => ∏ p ∈ splitBelow K, splitFactor p) atTop (𝓝 0) := by
  have hbound (p : Nat.Primes) : 0 ≤ splitFactor p := by
    unfold splitFactor
    have hp : (2:ℝ)≤p := by exact_mod_cast p.prop.two_le
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp)
  have hle (p : Nat.Primes) : splitFactor p ≤ Real.exp (-2*(p:ℝ)⁻¹) := by
    calc
      _ = -2*(p:ℝ)⁻¹+1 := by unfold splitFactor; ring
      _ ≤ _ := Real.add_one_le_exp _
  have hlim : Tendsto (fun K => Real.exp (-(∑ p ∈ splitBelow K, (p:ℝ)⁻¹)*2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact (tendsto_mul_const_atBot_of_pos (by norm_num : (0:ℝ)<2)).mpr (tendsto_neg_atBot_iff.mpr split_reciprocal_limit)
  apply squeeze_zero (fun K => Finset.prod_nonneg (fun p _ => hbound p)) (fun K => ?_) hlim
  calc
    _ ≤ ∏ p ∈ splitBelow K, Real.exp (-2*(p:ℝ)⁻¹) :=
      Finset.prod_le_prod (fun p _ => hbound p) (fun p _ => hle p)
    _ = _ := by rw [← Real.exp_sum,← Finset.mul_sum]; congr 1; ring

/-- The actual prime predicate in the pinned conjecture, counted on its original inputs. -/
theorem original_prime_density_zero :
    Tendsto (fun N : ℕ => ((primeInputs N).card:ℝ)/N) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (by positivity)
  · intro b hb
    obtain ⟨K,hK⟩ := ((tendsto_order.mp prime_sieve_mass_zero).2 b hb).exists
    obtain ⟨q,S,hq,hm,hc⟩ := prime_count_sieve K
    let : NeZero q := ⟨hq.ne'⟩
    have hk : Tendsto (fun n : ℕ => (K:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim := hk.add (periodic_density S)
    rw [zero_add,hm] at hlim
    filter_upwards [(tendsto_order.mp hlim).2 b hK] with n hn
    have h : ((primeInputs n).card:ℝ) ≤ K + ((periodicSet S n).card:ℝ) := by exact_mod_cast hc n
    exact lt_of_le_of_lt ((div_le_div_of_nonneg_right h (Nat.cast_nonneg n)).trans_eq (by ring)) hn

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.split_reciprocal_limit
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.prime_sieve_mass_zero
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.original_prime_density_zero
