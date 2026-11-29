import HosoyaShiftedTailEstimate

/-! Equidistribution of residues of the ordinary prime sample in a fixed
modulus. The missing mass in nonunit classes is charged to the same
discrepancies as the reduced classes. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset Filter Real Topology CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture ShiftedPrimeTails
noncomputable section

def classCount (x M a : ℕ) := (x.primesLE.filter fun p => p%M=a).card

theorem unit_discrepancy (x M a : ℕ) (mp : 0<M) (lt : a<M) (au : a.Coprime M) :
    |(classCount x M a:ℝ)-x.primeCounting/(M.totient:ℝ)|≤E x M := by
  let _ : NeZero M := ⟨mp.ne'⟩
  let u := ZMod.unitOfCoprime a au
  have eq (n : ℕ) : n%M=a ↔ (n:ZMod M)=(u:ZMod M) := by
    rw [show (u:ZMod M)=(a:ZMod M) from ZMod.coe_unitOfCoprime ..,ZMod.natCast_eq_natCast_iff]
    change n%M=a ↔ n%M=a%M
    rw [Nat.mod_eq_of_lt lt]
  have count : classCount x M a=x.primeCountingMod M u := by
    unfold classCount Nat.primeCountingMod
    congr 1
    ext n
    simp only [mem_filter,mem_range,Nat.mem_primesLE,Nat.lt_succ_iff,eq,and_assoc]
  rw [count]
  exact le_ciSup_of_le (Finite.bddAbove_range _) u le_rfl

theorem all_residue_counts (x M : ℕ) (mp : 0<M) :
    ∑ a∈range M,classCount x M a=x.primeCounting := by
  unfold classCount
  rw [sum_card_fiberwise_eq_card_filter]
  simp [Nat.mod_lt _ mp,Nat.primesLE_card_eq_primeCounting]

theorem fixed_discrepancy (bv : BombieriVinogradov) {M : ℕ} (mp : 0<M) :
    Tendsto (fun x : ℕ => E x M/(x.primeCounting:ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun x => div_nonneg (E_nonneg x M mp) (by positivity)) _ (distributionError_limit bv)
  have top : Tendsto (fun x : ℕ => ⌊(x:ℝ)^(1/4:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [top.eventually_ge_atTop M] with x high
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact single_le_sum (fun n hn => E_nonneg x n (mem_Icc.mp hn).1) (mem_Icc.mpr ⟨mp,high⟩)

#print axioms fixed_discrepancy
#print axioms unit_discrepancy
end
end Arxiv.«2211.10788».ShiftedGcdLaw
