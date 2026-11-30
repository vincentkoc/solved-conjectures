import SternQuadraticRoots
import research.arxiv.«1104.1579».CunninghamBrunLowerSieve
import Batteries.Tactic.OpenPrivate

/-! # Finite Brun bounds for the two forbidden Stern residue classes -/

open Finset CunninghamChain CunninghamChain.BrunBlocks
namespace SternPrime.QuadraticSieve

open private binMean survival_le_mean odd_bin_error finite_brun_lower from
  research.arxiv.«1104.1579».CunninghamBrunLowerSieve

noncomputable def localMass (q i : ℕ) : ℝ := ∏ p ∈ band 4 i, (1-density (roots q) p)

noncomputable def sifted (q N J : ℕ) : Finset ℕ :=
  (range N).filter fun t => ∀ i : Fin J, (hits (band 4 i) (roots q) t).card=0

theorem band_inputs (q i j : ℕ) :
    let Q := band 4 i
    let r := 72+j+2
    let U := binMean Q r false (roots q)
    0 < localMass q i ∧ localMass q i ≤ U ∧
    binMean Q r true (roots q) ≤ (1/(2:ℝ)^(j+2))*U ∧
    Real.exp (-16) ≤ localMass q i := by
  dsimp only
  have hp : ∀ p ∈ band 4 i, p.Prime := fun p h => (mem_band.mp h).1
  have hb := band_density 4 i 2 (by norm_num) (by norm_num) (roots q)
    (fun p h hl => at_most_two q h (by omega))
  have low := euler_lower _ _ _ hb.1 hb.2
  have low' : Real.exp (-16) ≤ localMass q i := by norm_num [localMass] at low ⊢; exact low
  have pos := (Real.exp_pos _).trans_le low'
  have u := survival_le_mean (band 4 i) (72+j+2) hp (roots q)
  have uu : 0 ≤ binMean (band 4 i) (72+j+2) false (roots q) := pos.le.trans u
  refine ⟨pos,u,?_,low'⟩
  refine (odd_bin_error _ _ _ hp _ hb.1 hb.2).trans (mul_le_mul_of_nonneg_right ?_ uu)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have exp : Real.exp (6*(4*(2:ℕ):ℝ)) ≤ (2:ℝ)^72 := by
    convert sufficient_depth 2 using 1 <;> norm_num
  calc
    _ ≤ (2:ℝ)^72 * 2^(j+2) := mul_le_mul_of_nonneg_right exp (by positivity)
    _ ≤ _ := by rw [← pow_add,one_mul]; apply pow_le_pow_right₀ (by norm_num); omega

theorem finite_sieve (q N J : ℕ) :
    (N:ℝ)*((∏ i : Fin J, localMass q i)/2) ≤
      (sifted q N J).card + ((J:ℝ)+1)*(level 4 J:ℝ)^604 := by
  classical
  let Q (i : Fin J) := band 4 i.val
  let r (i : Fin J) := 72+i.rev.val+2
  let z (i : Fin J) := level 4 (i.val+1)
  let U (i : Fin J) := binMean (Q i) (r i) false (roots q)
  let ε (i : Fin J) := 1/(2:ℝ)^(i.rev.val+2)
  have input (i : Fin J) := band_inputs q i.val i.rev.val
  have ub (i : Fin J) : 0 ≤ U i := (input i).1.le.trans (input i).2.1
  have ret := finite_brun_lower N Q r z (fun i => by dsimp [z,level]; positivity)
    (band_disjoint (J:=J) (by norm_num : 0<4))
    (fun i p h => ⟨(mem_band.mp h).1,(mem_band.mp h).2.2⟩) (roots q) ε ub
    (fun i => (input i).2.2.1)
  dsimp only at ret
  have mass := prod_le_prod (s:=(univ:Finset (Fin J))) (fun i _ => (input i).1.le)
    (fun i _ => (input i).2.1)
  change (∏ i : Fin J, localMass q i) ≤ ∏ i, U i at mass
  have half : (1/2:ℝ) ≤ 1-∑ i, ε i := by linarith only [geometric_errors J]
  have main := mul_le_mul half mass (prod_nonneg fun i _ => (input i).1.le)
    ((by norm_num : (0:ℝ)≤1/2).trans half)
  have cost := band_cost 4 J 72 (by norm_num)
  have bound := (mul_le_mul_of_nonneg_left main (Nat.cast_nonneg N)).trans ret
  rw [Fintype.card_fin] at bound
  have extra := mul_le_mul_of_nonneg_left cost (by positivity : (0:ℝ)≤(J:ℝ)+1)
  have result := bound.trans (add_le_add (le_refl _) extra)
  convert! result using 1
  · ring
  · congr 2
    congr 1
    ext t
    simp only [sifted,mem_filter,Q]

end SternPrime.QuadraticSieve

#print axioms SternPrime.QuadraticSieve.band_inputs
#print axioms SternPrime.QuadraticSieve.finite_sieve
