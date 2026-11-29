import HosoyaReducedPrimeDiscrepancy
import HosoyaPrimeGcdHistograms

/-! A single fixed-modulus discrepancy estimate valid for all images
of the ordinary prime sample under residue tests. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset Filter Real Topology CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

def expectedCount (x M a : ℕ) : ℝ := if a.Coprime M then x.primeCounting/(M.totient:ℝ) else 0

theorem residue_discrepancy (x M : ℕ) (mp : 0<M) :
    ∑ a∈range M,|(classCount x M a:ℝ)-expectedCount x M a| ≤ 2*(M.totient:ℝ)*E x M := by
  let D := fun a => (classCount x M a:ℝ)-expectedCount x M a
  let N := (range M).filter fun a => ¬a.Coprime M
  let U := reduced M
  have phi : 0<(M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr mp
  have total : ∑ a∈range M,D a=0 := by
    simp only [D,sum_sub_distrib,expectedCount,←sum_filter,sum_const,nsmul_eq_mul,←Nat.cast_sum,all_residue_counts x M mp]
    rw [show ((range M).filter (·.Coprime M)).card=M.totient from reduced_card M]
    field_simp
    ring
  have part (g : ℕ→ℝ) : ∑ a∈U,g a+∑ a∈N,g a=∑ a∈range M,g a := sum_filter_add_sum_filter_not ..
  have non (a : ℕ) (ha : a∈N) : |D a|=D a := by
    simp [D,expectedCount,(mem_filter.mp ha).2]
  have units : ∑ a∈U,|D a|≤M.totient*E x M := by
    calc
      _ ≤ ∑ _a∈U,E x M := sum_le_sum fun a ha => by
        simpa only [D,expectedCount,if_pos (mem_filter.mp ha).2] using
          unit_discrepancy x M a mp (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2
      _ = _ := by simp [U,reduced_card]
  have other := abs_sum_le_sum_abs D U
  have neg := neg_le_abs (∑ a∈U,D a)
  have eq := (part D).trans total
  change (∑ a∈range M,|D a|)≤_
  rw [←part (fun a => |D a|),sum_congr (s₁:=N) rfl non]
  linarith

theorem histogram_residue_bound (x M : ℕ) (mp : 0<M) (xp : x.primeCounting≠0) (f : ℕ→ℕ) :
    ‖empirical x (fun p => f (p%M))-residueLaw M f‖ ≤
      (2*(M.totient:ℝ)*E x M)/(x.primeCounting:ℝ) := by
  have pp : (x.primeCounting:ℝ)≠0 := by exact_mod_cast xp
  have phi : (M.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr mp).ne'
  let V := fun a : ℕ => atom (f a)
  have group : (∑ p∈x.primesLE,V (p%M))=∑ a∈range M,(classCount x M a:ℝ) • V a := by
    calc
      _ = ∑ a∈range M,∑ p∈x.primesLE.filter (fun p => p%M=a),V (p%M) :=
        (sum_fiberwise_of_maps_to (fun p _ => mem_range.mpr (Nat.mod_lt p mp)) _).symm
      _ = _ := by
        apply sum_congr rfl
        intro a _
        calc
          _ = ∑ _p∈x.primesLE.filter (fun p => p%M=a),V a :=
            sum_congr rfl fun p h => congrArg V (mem_filter.mp h).2
          _ = _ := by simp [classCount, Nat.cast_smul_eq_nsmul]
  have modl : ∑ a∈range M,expectedCount x M a • V a=
      ((x.primeCounting:ℝ)/(M.totient:ℝ)) • ∑ a∈reduced M,V a := by
    simp only [expectedCount,ite_smul,zero_smul,←sum_filter,smul_sum,reduced]
  have identity : empirical x (fun p => f (p%M))-residueLaw M f=
      (x.primeCounting:ℝ)⁻¹ • ∑ a∈range M,((classCount x M a:ℝ)-expectedCount x M a) • V a := by
    simp only [empirical,residueLaw,histogram]
    rw [Nat.primesLE_card_eq_primeCounting,reduced_card]
    change _ • (∑ p∈x.primesLE,V (p%M))-_ • (∑ a∈reduced M,V a)=_
    rw [group]
    simp only [sub_smul,sum_sub_distrib,smul_sub,modl,smul_smul]
    rw [show (x.primeCounting:ℝ)⁻¹*((x.primeCounting:ℝ)/M.totient)=(M.totient:ℝ)⁻¹ by field_simp]
  rw [identity,norm_smul,Real.norm_of_nonneg (by positivity)]
  have normed := norm_sum_le (range M) (fun a => ((classCount x M a:ℝ)-expectedCount x M a) • V a)
  have vnorm (a : ℕ) : ‖V a‖=1 := by simp [V,atom]
  simp only [norm_smul,vnorm,Real.norm_eq_abs,mul_one] at normed
  exact (mul_le_mul_of_nonneg_left (normed.trans (residue_discrepancy x M mp)) (inv_nonneg.mpr (Nat.cast_nonneg x.primeCounting))).trans_eq (by ring)

#print axioms residue_discrepancy
#print axioms histogram_residue_bound
end
end Arxiv.«2211.10788».ShiftedGcdLaw
