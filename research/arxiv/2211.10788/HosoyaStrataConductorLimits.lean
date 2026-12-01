import HosoyaInertAgreementProduct
import HosoyaPrimeIndexEulerLimit
import HosoyaPrimitivePairEulerProduct

/-! The three finite-depth densities approach explicit multiples of the same odd Euler product. -/
namespace Arxiv.«2211.10788».PrimeIndexStrata
open Finset Filter Topology PrimaryObstructions OddHosoyaAction OddHosoyaAction.QuadraticCRT AlmostPrimeSupport SimultaneousPrimitive
open scoped Classical
noncomputable section

def stratum : Option Bool → ℕ → Prop
  | none,p => ¬IsSquare (-1:ZMod p)
  | some half,p => ¬IsSquare (5:ZMod p) ∧ (half=true → IsSquare (-1:ZMod p))

def gate : Option Bool → ℕ → Prop
  | none,p => oddPair p
  | some half,p => inertGate half p

def bankMass : Option Bool → Finset Nat.Primes → (ℕ → ℝ) → ℝ
  | none,s,v => symmetricMass s v/2
  | some half,s,v => inertMass s v half

def scale : Option Bool → ℝ
  | none => 37333/149112
  | some true => 1085/7848
  | some false => 1085/3924

def euler := ∏' l : OddPrime, (1-2*fullMass l.val.val)
def stratumDensity (a : Option Bool) := scale a*euler

theorem gate_iff {p : ℕ} [Fact p.Prime] (big : 11<p) (a : Option Bool) :
    gate a p ↔ stratum a p ∧ IsSquare (-11:ZMod p) := by
  cases a with
  | none => simp only [gate,stratum,oddPair,minus_eleven_square big];tauto
  | some h => simp only [gate,stratum,inertGate];tauto

theorem mass_depth (s : Finset Nat.Primes) (a : Option Bool) :
    Tendsto (fun r => bankMass a s (fun l => 2*truncMass l (r+1))) atTop (𝓝 (bankMass a s (fun l => 2*fullMass l))) := by
  have loc (l : Nat.Primes) : Tendsto (fun r => 2*truncMass l.val (r+1)) atTop (𝓝 (2*fullMass l.val)) :=
    ((truncMass_tendsto l.property).comp (tendsto_add_atTop_nat 1)).const_mul 2
  cases a with
  | none =>
    have m (l : Nat.Primes) : Tendsto (fun r => mass s (fun l => 2*truncMass l (r+1)) l) atTop
        (𝓝 (mass s (fun l => 2*fullMass l) l)) := by
      by_cases h : l∈s
      · simpa only [mass,if_pos h] using loc l
      · simp only [mass,if_neg h];exact tendsto_const_nhds
    have keep (l : Nat.Primes) := (tendsto_const_nhds (x:=(1:ℝ))).sub (m l)
    have twist (l : Nat.Primes) : Tendsto
        (fun r => if l=five ∨ l=eleven then -mass s (fun l => 2*truncMass l (r+1)) l else 1-mass s (fun l => 2*truncMass l (r+1)) l)
        atTop (𝓝 (if l=five ∨ l=eleven then -mass s (fun l => 2*fullMass l) l else 1-mass s (fun l => 2*fullMass l) l)) := by
      split_ifs
      · exact (m l).neg
      · exact keep l
    exact (((tendsto_finsetProd _ (fun l _ => keep l)).add (tendsto_finsetProd _ (fun l _ => twist l))).div_const 2).div_const 2
  | some half =>
    have keep (l : Nat.Primes) : Tendsto (fun r => localValue (fun l => 2*truncMass l (r+1)) l) atTop
        (𝓝 (localValue (fun l => 2*fullMass l) l)) := by
      unfold localValue
      split_ifs <;> first | exact tendsto_const_nhds | exact (tendsto_const_nhds (x:=(1:ℝ))).sub (loc l)
    exact (tendsto_finsetProd _ (fun l _ => keep l)).div_const _

theorem mass_full (a : Option Bool) (s : Finset Nat.Primes) (h5 : five∈s) (h11 : eleven∈s) :
    bankMass a s (fun l => 2*fullMass l)=scale a*∏ l∈s,(1-2*fullMass l.val) := by
  cases a with
  | none => rw [bankMass,full_symmetric_mass s h5 h11,scale];ring
  | some half =>
    have diff : five≠eleven := fun eq => (by decide : (5:ℕ)≠11) (congrArg Subtype.val eq)
    have e := mem_erase.mpr ⟨Ne.symm diff,h11⟩
    have pull (f : Nat.Primes → ℝ) : (∏ l∈s,f l)=((∏ l∈others s,f l)*f eleven)*f five := by
      rw [←prod_erase_mul s f h5,←prod_erase_mul (s.erase five) f e];rfl
    have rest : (∏ l∈others s,localValue (fun k => 2*fullMass k) l)=∏ l∈others s,(1-2*fullMass l.val) := by
      apply prod_congr rfl
      intro l h
      have m := mem_erase.mp h
      simp only [localValue,if_neg (mem_erase.mp m.2).1,if_neg m.1]
    change (∏ l∈s,localValue (fun l => 2*fullMass l) l)/(if half then 8 else 4)=_
    rw [pull (localValue (fun l => 2*fullMass l)),pull (fun l => 1-2*fullMass l.val),rest]
    have at5 : localValue (fun l => 2*fullMass l) five=1 := by simp [localValue]
    have at11 : localValue (fun l => 2*fullMass l) eleven=1 := by simp [localValue,Ne.symm diff]
    rw [at5,at11]
    cases half <;> norm_num [fullMass,five,eleven,scale] <;> ring

theorem mass_bank_limit (a : Option Bool) :
    Tendsto (fun m => bankMass a (primeBank m) (fun l => 2*fullMass l)) atTop (𝓝 (stratumDensity a)) := by
  have grow : Tendsto sectionAt atTop atTop := tendsto_atTop_finset_of_monotone
    (fun _ _ le q h => (section_mem q).mpr (((section_mem q).mp h).trans le))
    (fun q => ⟨q.val.val,(section_mem q).mpr le_rfl⟩)
  apply ((symmetric_product_converges.comp grow).const_mul (scale a)).congr'
  filter_upwards [eventually_ge_atTop 11] with m hm
  rw [mass_full a _ (mem_prime_bank.mpr ⟨show five.val ≤ m by change 5 ≤ m;omega,by decide⟩)
    (mem_prime_bank.mpr ⟨hm,by decide⟩)]
  congr 1
  exact prod_subtype_of_mem (fun q : Nat.Primes => 1-2*fullMass q.val) (fun q h => (mem_prime_bank.mp h).2)

#print axioms mass_bank_limit
#print axioms mass_depth
end
end Arxiv.«2211.10788».PrimeIndexStrata
