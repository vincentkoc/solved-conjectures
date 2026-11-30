import BalancedPrimeWindowShapes
import research.arxiv.«1104.1579».CunninghamSelbergSieve
import SternMertensProduct

/-! # A uniform sieve over short prime windows of arbitrary fixed order -/

open Finset Real
namespace BalancedPrimes.WindowCount

open scoped Classical in
noncomputable def residues {k H : ℕ} (w : Shape k H) (p : ℕ) : Finset (ZMod p) :=
  univ.image fun i => -((w i).val : ZMod p)

theorem residue_count {k H p : ℕ} (w : Shape k H) (inj : Function.Injective w) (hp : H<p) :
    (residues w p).card=2*k+1 := by
  classical
  unfold residues
  rw [card_image_of_injective]
  · simp
  · intro i j eq
    have a : (w i).val<p := by have := (w i).isLt; omega
    have b : (w j).val<p := by have := (w j).isLt; omega
    apply inj
    apply Fin.ext
    have e := congrArg ZMod.val (neg_inj.mp eq)
    simpa only [ZMod.val_natCast_of_lt a,ZMod.val_natCast_of_lt b] using e

open scoped Classical in
noncomputable def starts {k H : ℕ} (w : Shape k H) (z N : ℕ) : Finset ℕ :=
  (range N).filter fun a => z<a ∧ ∀ i, (a+(w i).val).Prime

theorem omitted_product {z T : ℕ} (hT : 2 ≤ T+1) :
    ∏ p ∈ z.primesLE.filter (fun p => p≤T), (1-1/(p:ℝ))⁻¹ ≤ exp 4*(1+log (T+1:ℕ)) := by
  let Q := (T+1).primesBelow
  have pp {p : ℕ} (h : p∈Q) := Nat.prime_of_mem_primesBelow h
  have pos {p : ℕ} (h : p∈Q) : 0<1-1/(p:ℝ) := by
    have pr : 1<(p:ℝ) := by exact_mod_cast (pp h).one_lt
    exact sub_pos.mpr (by simpa only [one_div] using inv_lt_one_of_one_lt₀ pr)
  have sub : z.primesLE.filter (fun p => p≤T) ⊆ Q := by
    intro p hp
    obtain ⟨pr,bd⟩ := mem_filter.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_of_mem_primesLE pr⟩
  have all : ∏ p ∈ Q, (1-(p:ℝ)⁻¹) ≤ ∏ p ∈ z.primesLE.filter (fun p => p≤T), (1-(p:ℝ)⁻¹) :=
    prod_le_prod_of_subset_of_le_one sub (fun p h => by simpa [one_div] using (pos h).le)
      (fun p _ _ => sub_le_self _ (by positivity))
  have mert := (SternPrime.QuadraticSieve.prime_product_lower hT).trans all
  have lpos : 0<1+log (T+1:ℕ) := by linarith only [log_natCast_nonneg (T+1)]
  simp only [one_div,prod_inv_distrib]
  have h := one_div_le_one_div_of_le (div_pos (exp_pos _) lpos) mert
  rw [one_div_div,exp_neg,div_inv_eq_mul] at h
  simpa only [one_div,mul_comm] using h

theorem shape_sieve {k H z N : ℕ} (w : Shape k H) (inj : Function.Injective w)
    (hz : 1<z) (level : (z^(4*(2*k+1)))^4 ≤ N) :
    ((starts w z N).card:ℝ)*(log ((z:ℝ)+1))^(2*k+1) ≤
      6*(exp 4*(1+log (max H (2*(2*k+1))+1:ℕ)))^(2*k+1)*N := by
  classical
  let T := max H (2*(2*k+1))
  let E := z.primesLE.filter fun p => p≤T
  have sieve := CunninghamChain.finite_residue_sieve_bound E (residues w) (starts w z N)
    (k:=2*k+1) (by omega) hz (filter_subset _ _) (fun p hp => by
      obtain ⟨pr,out⟩ := mem_sdiff.mp hp
      have hi : T<p := by simpa [E,pr] using out
      exact ⟨(le_max_right _ _).trans_lt hi,residue_count w inj ((le_max_left _ _).trans_lt hi)⟩)
    (filter_subset _ _) (fun a ha p hp bad => by
      obtain ⟨_,hi,all⟩ := mem_filter.mp ha
      obtain ⟨pr,_⟩ := mem_sdiff.mp hp
      obtain ⟨i,_,eq⟩ := mem_image.mp bad
      have e : ((a+(w i).val:ℕ):ZMod p)=0 := by push_cast; rw [← eq]; simp
      have d := (ZMod.natCast_eq_zero_iff _ p).mp e
      have he := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE pr) (all i)).mp d
      have := Nat.le_of_mem_primesLE pr
      omega) level
  have e := omitted_product (z:=z) (T:=T) (by dsimp [T]; omega)
  have nonneg : 0 ≤ ∏ p ∈ E, (1-1/(p:ℝ))⁻¹ := by
    apply prod_nonneg
    intro p hp
    have pr := (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_lt
    have pr' : (1:ℝ)<p := by exact_mod_cast pr
    exact inv_nonneg.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      pr'.le |>.trans_eq (by norm_num)))
  exact sieve.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg e _) (by norm_num)) (Nat.cast_nonneg N))

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.residue_count
#print axioms BalancedPrimes.WindowCount.omitted_product
#print axioms BalancedPrimes.WindowCount.shape_sieve
