import CunninghamResidualRoots
import CunninghamDiscardSmallSeeds

/-! After dividing out the exact common fixed divisor, both Cunningham prefixes
are simultaneously power-rough on many prime seeds in every large window. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset Filter Real PrimeModulusSieve BrunBlocks PrimeSeedSieve
open scoped Classical Topology
noncomputable section

def roughExponent (n : ℕ) := 2*truncationLevel (2*n)

def roughSeeds (n x : ℕ) : Finset ℕ :=
  x.primesLE.filter fun p => ∀ q : ℕ, q.Prime → q ∣ residual (n+1) p → x < q^(roughExponent n)

theorem power_rough_count_of_bv (bv : BombieriVinogradov) (n : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ x : ℕ in atTop, c*x/log x^(2*n+1) ≤ ((roughSeeds n x).card : ℝ) := by
  let H := 8*(2*n)^2+4*n+2
  have hH : 1 < H := by dsimp [H];omega
  obtain ⟨W,a,wp,ua,away,small⟩ := reduced_progression (n+1) H
  obtain ⟨c,cp,lower⟩ := rough_progression_count bv H (2*n) W hH (by dsimp [H];omega)
    (by dsimp [H];omega) wp a ua away (blocked n)
    (fun q h _ => blocked_card n q h) (fun q h _ => blocked_units n q h)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [lower,discard_small_count c cp (2*n+1)] with x bounds remove
  obtain ⟨J,lo,hi,bnd⟩ := bounds
  let S := survivors x H J W a (blocked n)
  let Z := level H J
  have zpos : 0 < Z := by dsimp [Z,level];positivity
  have zs : Z ≤ x.sqrt := Nat.le_sqrt.mpr (by
    rw [←sq]
    exact (Nat.pow_le_pow_right zpos (show 2 ≤ truncationLevel (2*n) by dsimp [truncationLevel];omega)).trans lo)
  apply (remove S bnd).trans
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro p h
  obtain ⟨hS,late⟩ := mem_filter.mp h
  obtain ⟨base,hits⟩ := mem_filter.mp (show p ∈ (sample x W a).filter _ from hS)
  obtain ⟨inwin,cls⟩ := mem_filter.mp base
  have pp := (Nat.mem_primesLE.mp inwin).2
  apply mem_filter.mpr ⟨inwin,?_⟩
  intro q qp factor
  by_cases high : Z < q
  · exact hi.trans_le (Nat.pow_le_pow_left high.le _)
  have qbound := le_of_not_gt high
  by_cases low : q ≤ H
  · exact (small p pp.pos cls q (Nat.mem_primesLE.mpr ⟨low,qp⟩) factor).elim
  obtain ⟨i,inside⟩ := band_cover (J:=J) qp (lt_of_not_ge low) qbound
  have nb := blocked_of_dvd n qp (by dsimp [H] at low;omega) pp
    (ne_of_lt (qbound.trans_lt (zs.trans_lt late))) factor
  have hq : q∈BrunBlocks.hits (band H i) (blocked n) p := mem_filter.mpr ⟨inside,nb⟩
  exact (notMem_empty q ((card_eq_zero.mp (hits i)) ▸ hq)).elim

#print axioms power_rough_count_of_bv
end
end CunninghamChain.PairedFixedDivisor
