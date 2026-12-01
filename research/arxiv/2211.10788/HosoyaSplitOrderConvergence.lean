import HosoyaSplitBankLevels
import HosoyaDyadicAgreementMean
import HosoyaStrataConductorLimits

/-! Convergence of the finite split-class products with both exceptional odd factors. -/
namespace Arxiv.«2211.10788».SplitPrimeIndex
open Finset Filter Topology OddHosoyaAction OddHosoyaAction.QuadraticCRT AlmostPrimeSupport
open SimultaneousPrimitive
open scoped Classical
noncomputable section

def finiteValue (s : Finset Nat.Primes) (r : ℕ) : ℝ :=
  ((1-2*truncMass 2 (r+1))/8)*∏ l∈s,localValue (fun q => 2*truncMass q (r+1)) l
def fullValue (s : Finset Nat.Primes) : ℝ :=
  (3/56)*∏ l∈s, localValue (fun q => 2*fullMass q) l
def residualDensity := (8359/173964:ℝ)*PrimeIndexStrata.euler
def totalDensity := (75965/173964:ℝ)*PrimeIndexStrata.euler

theorem depth_limit (s : Finset Nat.Primes) : Tendsto (finiteValue s) atTop (𝓝 (fullValue s)) := by
  have loc (l : Nat.Primes) := ((truncMass_tendsto l.property).comp (tendsto_add_atTop_nat 1)).const_mul (2:ℝ)
  have each (l : Nat.Primes) : Tendsto (fun r => localValue (fun q => 2*truncMass q (r+1)) l) atTop
      (𝓝 (localValue (fun q => 2*fullMass q) l)) := by
    unfold localValue
    split_ifs <;> first | exact (tendsto_const_nhds (x:=(1:ℝ))).sub ((loc l).const_mul 2)
                        | exact (tendsto_const_nhds (x:=(1:ℝ))).sub (loc l)
  change Tendsto (fun r => finiteValue s r) _ _
  simpa only [dyadic_mean,finiteValue,fullValue] using dyadic_limit.mul (tendsto_finsetProd s (fun l _ => each l))

theorem full_value_eq (s : Finset Nat.Primes) (h5 : five∈s) (h11 : eleven∈s) :
    fullValue s=(8359/173964:ℝ)*∏ l∈s,(1-2*fullMass l.val) := by
  have diff : five≠eleven := fun eq => (by decide : (5:ℕ)≠11) (congrArg Subtype.val eq)
  have e := mem_erase.mpr ⟨Ne.symm diff,h11⟩
  have pull (f : Nat.Primes → ℝ) : (∏ l∈s,f l)=((∏ l∈others s,f l)*f eleven)*f five := by
    rw [←prod_erase_mul s f h5,←prod_erase_mul (s.erase five) f e];rfl
  have rest : (∏ l∈others s,localValue (fun q => 2*fullMass q) l)=∏ l∈others s,(1-2*fullMass l.val) := by
    apply prod_congr rfl
    intro l h
    have m := mem_erase.mp h
    simp only [localValue,if_neg (mem_erase.mp m.2).1,if_neg m.1]
  rw [fullValue,pull (localValue _),pull (fun l => 1-2*fullMass l.val),rest]
  simp only [localValue,if_neg (Ne.symm diff)]
  norm_num [fullMass,five,eleven]
  ring

theorem bank_limit : Tendsto (fun m => fullValue (primeBank m)) atTop (𝓝 residualDensity) := by
  have grow : Tendsto sectionAt atTop atTop := tendsto_atTop_finset_of_monotone
    (fun _ _ le q h => (section_mem q).mpr (((section_mem q).mp h).trans le))
    (fun q => ⟨q.val.val,(section_mem q).mpr le_rfl⟩)
  apply ((symmetric_product_converges.comp grow).const_mul (8359/173964:ℝ)).congr'
  filter_upwards [eventually_ge_atTop 11] with m hm
  rw [full_value_eq _ (mem_prime_bank.mpr ⟨show five.val ≤ m by change 5 ≤ m;omega,by decide⟩)
    (mem_prime_bank.mpr ⟨hm,by decide⟩)]
  congr 1
  exact prod_subtype_of_mem (fun q : Nat.Primes => 1-2*fullMass q.val) (fun q h => (mem_prime_bank.mp h).2)

#print axioms full_value_eq
#print axioms depth_limit
#print axioms bank_limit
end
end Arxiv.«2211.10788».SplitPrimeIndex
