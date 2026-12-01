import HosoyaSplitFactorProduct
import HosoyaInertAgreementProduct
import HosoyaDyadicFirstDifference

/-! The dyadic tower and all odd conductor components in one modulus. -/
namespace Arxiv.«2211.10788».SplitPrimeIndex
open Finset OddHosoyaAction OddHosoyaAction.QuadraticCRT PrimeIndexStrata AlmostPrimeSupport
open scoped Classical
noncomputable section
variable (s : Finset Nat.Primes) (r : ℕ)

abbrev component : Option s → ℕ
  | none => 2^(r+2)
  | some i => degree r i

instance component_ne (i : Option s) : NeZero (component s r i) := by
  cases i <;> unfold component <;> infer_instance

def bankLevel := ∏ i : Option s,component s r i

instance bank_ne : NeZero (bankLevel s r) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
theorem component_div (i : Option s) : component s r i∣bankLevel s r := dvd_prod_of_mem _ (mem_univ _)

theorem components_coprime (odds : ∀ i∈s,Odd i.val) :
    Pairwise (fun i j => (component s r i).Coprime (component s r j)) := by
  have two (i : s) : (2^(r+2)).Coprime (degree r i) :=
    ((Nat.coprime_two_left.mpr (odds i.val i.prop)).pow_left _).pow_right _
  rintro (_|i) (_|j) ne
  · exact (ne rfl).elim
  · exact two j
  · exact (two i).symm
  · exact coprime r (fun eq => ne (congrArg some eq))

theorem divides_220 (h5 : five∈s) (h11 : eleven∈s) : 220∣bankLevel s r := by
  have a := (fourDiv r).trans (component_div s r none)
  have b : 5∣bankLevel s r := (baseDivides r ⟨five,h5⟩).trans (component_div s r (some ⟨five,h5⟩))
  have c : 11∣bankLevel s r := (baseDivides r ⟨eleven,h11⟩).trans (component_div s r (some ⟨eleven,h11⟩))
  exact (by decide : Nat.Coprime 20 11).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd a b) c

abbrev Indices := Fin (r+2) ⊕ s × Fin (r+1)
abbrev testLevel : Indices s r → ℕ
  | .inl i => levelAt 2 i
  | .inr (i,j) => levelAt (primeAt i) j

instance test_ne (i : Indices s r) : NeZero (testLevel s r i) := by
  rcases i with i|⟨i,j⟩ <;> unfold testLevel <;> infer_instance

theorem test_div (j : Indices s r) : testLevel s r j∣bankLevel s r := by
  rcases j with j|⟨i,j⟩
  · exact (level_dvd 2 j).trans (component_div s r none)
  · exact (level_dvd (primeAt i) j).trans (component_div s r (some i))

def allTests (p : ℕ) := oddTests s (r+1) p ∧
    ∀ i : Fin (r+2), (0<Erdos478.FrobeniusCounts.primeRoots (DicksonModels.model ℤ (levelAt 2 i) false) p ↔
      0<Erdos478.FrobeniusCounts.primeRoots (DicksonModels.model ℤ (levelAt 2 i) true) p)

def dataWeight (v : Indices s r × Bool → ℕ) : ℝ :=
  agreement (fun j : Fin (r+2) × Bool => v (.inl j.1,j.2))*
    bankWeight s r (fun j => v (.inr j.1,j.2))

theorem weight_prime (p : ℕ) : dataWeight s r
    (fun j => Erdos478.FrobeniusCounts.primeRoots (DicksonModels.model ℤ (testLevel s r j.1) j.2) p)=
    if allTests s r p then 1 else 0 := by
  unfold dataWeight
  change agreement _*bankWeight s r (fun j => Erdos478.FrobeniusCounts.primeRoots
    (DicksonModels.model ℤ (levelAt (primeAt j.1.1) j.1.2) j.2) p)=_
  rw [bank_weight_prime]
  let D := ∀ i : Fin (r+2), (0<Erdos478.FrobeniusCounts.primeRoots (DicksonModels.model ℤ (levelAt 2 i) false) p ↔
    0<Erdos478.FrobeniusCounts.primeRoots (DicksonModels.model ℤ (levelAt 2 i) true) p)
  let v := fun j : Fin (r+2) × Bool => Erdos478.FrobeniusCounts.primeRoots (DicksonModels.model ℤ (levelAt 2 j.1) j.2) p
  have yes (h : D) : agreement v=1 := if_pos h
  have no (h : ¬D) : agreement v=0 := if_neg h
  change agreement v*(if oddTests s (r+1) p then 1 else 0)=(if allTests s r p then 1 else 0)
  by_cases h : D
  · by_cases o : oddTests s (r+1) p
    · rw [yes h,if_pos o,if_pos (show allTests s r p from ⟨o,h⟩),mul_one]
    · rw [yes h,if_neg o,if_neg (show ¬allTests s r p from fun q => o q.1),mul_zero]
  · rw [no h,zero_mul,if_neg (show ¬allTests s r p from fun q => h q.2)]

theorem weight_motion (M : Motion (bankLevel s r)) : dataWeight s r
    (fun j => (M.reduce (test_div s r j.1)).fixedCount j.2)=
    motionAgreement 2 (r+2) (M.reduce (component_div s r none))*
      ∏ i : s, motionAgreement (primeAt i) (r+1) (M.reduce (component_div s r (some i))) := by
  unfold dataWeight bankWeight motionAgreement
  congr 1
  · congr 1
    funext j
    rw [Motion.reduce_trans]
  · apply prod_congr rfl
    intro i _
    congr 1
    funext j
    rw [Motion.reduce_trans]

#print axioms divides_220
#print axioms weight_motion
end
end Arxiv.«2211.10788».SplitPrimeIndex
