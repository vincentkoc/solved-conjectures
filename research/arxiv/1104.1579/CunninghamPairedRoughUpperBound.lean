import CunninghamPairedRoughLowerBound
import CunninghamResidualPrimeWitness
import CunninghamDistinctPairedResidues
import CunninghamRoughUpperComparison

/-! A prime divisor in any forbidden large-prime class survives fixed-divisor
normalization. The upper sieve therefore bounds the same set as the lower sieve. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset Filter Real PrimeModulusSieve BrunBlocks PrimeSeedSieve
open scoped Classical Topology
noncomputable section

private theorem rough_subset {n x H J : ℕ} (hH : 2 ≤ H) (large : n+2 ≤ H)
    (cut : (level H J)^(roughExponent n) ≤ x) :
    roughSeeds n x ⊆ survivors x H J 1 0 (blocked n) := by
  intro p hp
  obtain ⟨win,rough⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨win,Subsingleton.elim _ _⟩,?_⟩
  intro i
  apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro q hit
  obtain ⟨bandq,bad⟩ := mem_filter.mp hit
  have all : q ∈ bandPrimes H J := union_bands (by omega : 0<H) J ▸ mem_biUnion.mpr ⟨i,mem_univ _,bandq⟩
  obtain ⟨qp,lo,hi⟩ := mem_bandPrimes.mp all
  have factor := residual_dvd_of_blocked qp (by omega) (by omega) (Nat.prime_of_mem_primesLE win).pos bad
  exact (rough q qp factor).not_ge ((Nat.pow_le_pow_left hi _).trans cut)

theorem power_rough_upper_of_bv (bv : BombieriVinogradov) (n : ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ x : ℕ in atTop, ((roughSeeds n x).card:ℝ) ≤ K*x/log x^(2*n+1) := by
  let k := 2*n
  let H := max (2^(n+1)) (2*k+n+3)
  have highPow : 2^(n+1) ≤ H := le_max_left _ _
  have highLin : 2*k+n+3 ≤ H := le_max_right _ _
  have hH : 1 < H := by omega
  have width : 2*k ≤ H := by omega
  let L := roughExponent n
  have two : 2 ≤ L := by dsimp [L,roughExponent,truncationLevel];omega
  obtain ⟨C,cp,err⟩ := weighted_bombieri_vinogradov bv k (k+1) (by omega)
  obtain ⟨K,kp,an⟩ := upper_comparison H k L (by omega) cp
  obtain ⟨N,hN⟩ := eventually_atTop.mp prime_euler_product_log_bounds
  refine ⟨K,kp,?_⟩
  filter_upwards [err,an,cutoff_levels (W:=N) hH two] with x he ha hx
  obtain ⟨J,nz,low,high,_⟩ := hx
  let Z := level H J
  have hZ : H ≤ Z := by simpa [Z,level] using (level_mono (H:=H) (by omega : 0<H) (Nat.zero_le J))
  have zp : 0<Z := by omega
  have start : Z^(truncationLevel k) ≤ x := (Nat.pow_le_pow_right zp
    (show truncationLevel k ≤ L by dsimp [L,roughExponent,k];omega)).trans low
  have hz1 : IsUnit (0:ZMod 1) := Subsingleton.elim (1:ZMod 1) 0 ▸ isUnit_one
  have upper := (progression_sieve_bounds x H J k 1 hH width (by decide) 0 hz1
    (fun q _ _ => Nat.coprime_one_left q) (blocked n) (fun q qp _ => blocked_card n q qp)
    (fun q qp _ => blocked_units n q qp) (by omega : 1≤Z) start _ he).2
  simp only [Nat.totient_one,Nat.cast_one,div_one] at upper
  have prod := equal_width_product hZ width (fun q => (blocked n q).card) (by
    intro q h
    obtain ⟨qp,lo,_⟩ := mem_bandPrimes.mp (show q∈bandPrimes H J from h)
    exact blocked_card_exact n q qp (by omega) (highPow.trans_lt lo))
  have sub := rough_subset (n:=n) (by omega : 2 ≤ H) (by omega) low
  calc
    _ ≤ ((survivors x H J 1 0 (blocked n)).card:ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ ≤ _ := upper
    _ ≤ 2*x.primeCounting*(mertensProduct H/mertensProduct Z)^k+C*x/log x^(k+1) :=
      add_le_add (mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ 2*(x.primeCounting:ℝ))) le_rfl
    _ ≤ _ := ha Z zp high.le (hN Z nz).1

#print axioms power_rough_upper_of_bv
end
end CunninghamChain.PairedFixedDivisor
