import HosoyaUniversalIndexMasks
import HosoyaInertGapSquareTail
import HosoyaTowerTruncation
import HosoyaProgressionDensityTransfer

/-! Ordinary-prime error for finite represented-index masks.
The large-prime part is a prime-square sieve and the finite small-prime
part is a sum of two reduced residue class counts at each prime. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open Filter Topology Finset PrimaryObstructions NormOrderGaps HosoyaCoindexFibres ProgressionDensities
open Arxiv.«2501.03234».ThetaNaturalPrimeMeans
open scoped Classical
noncomputable section

def smallBank (L : ℕ) := L.primesLE.subtype Nat.Prime

def cell (q : Nat.Primes) (R p : ℕ) :=
  let d := q.val^(R+1)
  p%d=1 ∨ p%d=d-1

def smallCells (L R p : ℕ) := ∃ q∈smallBank L,cell q R p

def cellSum (L R X : ℕ) : ℝ := ∑ q∈smallBank L,
  (share (fun p => p%(q.val^(R+1))=1) X + share (fun p => p%(q.val^(R+1))=q.val^(R+1)-1) X)

theorem share_or (A B : ℕ → Prop) (X : ℕ) :
    share (fun p => A p ∨ B p) X ≤ share A X + share B X := by
  unfold share
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  have split : X.primesLE.filter (fun p => A p ∨ B p)=X.primesLE.filter A ∪ X.primesLE.filter B := by
    ext p
    simp only [mem_filter,mem_union]
    tauto
  convert (split ▸ card_union_le (X.primesLE.filter A) (X.primesLE.filter B)) using 1
  congr 1
  ext p
  simp only [mem_filter]

theorem share_any {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) (X : ℕ) :
    share (fun p => ∃ q∈s,P q p) X ≤ ∑ q∈s,share (P q) X := by
  induction s using Finset.induction_on with
  | empty => simp [share]
  | @insert q s outside ih =>
    simp only [exists_mem_insert,sum_insert outside]
    exact (share_or (P q) _ X).trans (by linarith only [ih])

theorem small_share (L R X : ℕ) : share (smallCells L R) X ≤ cellSum L R X := by
  apply (share_any (smallBank L) (fun q => cell q R) X).trans
  exact sum_le_sum fun q _ => share_or _ _ X

theorem cellSum_limit (ap : ProgressionMangoldt) (L R : ℕ) :
    Tendsto (cellSum L R) atTop (𝓝 (tailBound (smallBank L) R)) := by
  unfold cellSum tailBound
  apply tendsto_finsetSum
  intro q _
  let d := q.val^(R+1)
  have hd : 1 < d := Nat.one_lt_pow (Nat.succ_ne_zero _) q.property.one_lt
  have H₁ := class_prime_density ap hd.le (Nat.coprime_one_left d) hd
  have H₂ := class_prime_density ap hd.le ((Nat.coprime_self_sub_left hd.le).mpr (Nat.coprime_one_left d))
    (show d-1 < d by omega)
  convert H₁.add H₂ using 1
  · rfl
  · congr 1; ring

variable {ι : Type*} (F : (ι → ℕ) → ℕ)

theorem agrees_outside (compat : Compatible F) {L R p : ℕ}
    (onto : ∀ q : ℕ,q.Prime → L < q → ∀ n,Represents F q n)
    (pr : p.Prime) (big : 11 < p) (clear : ¬(largeSquare L p ∨ smallCells L R p)) :
    Occurs F p ↔ Mask F (modulus L R) p := by
  let : Fact p.Prime := ⟨pr⟩
  apply (mask_exact F compat big onto ?_ ?_).symm
  · intro q qp small dv
    apply clear
    right
    have mem : (⟨q,qp⟩ : Nat.Primes)∈smallBank L := by
      simp only [smallBank,mem_subtype,Nat.mem_primesLE]
      exact ⟨small,qp⟩
    exact ⟨_,mem,neighbor_residues (Nat.one_lt_pow (Nat.succ_ne_zero _) qp.one_lt) pr.pos (size_signs dv)⟩
  · intro q qp above dv
    exact clear (Or.inl ⟨inferInstance,big,q,qp,above,dv⟩)

theorem joint_mask_error {κ : Type*} (forms : κ → (ι → ℕ) → ℕ)
    (compat : ∀ j,Compatible (forms j)) (L R X : ℕ)
    (onto : ∀ j q,q.Prime → L < q → ∀ n,Represents (forms j) q n)
    (B : (κ → Prop) → Prop) :
    dist (share (fun p => B (fun j => Occurs (forms j) p)) X)
      (share (fun p => B (fun j => Mask (forms j) (modulus L R) p)) X) ≤
      12/X.primeCounting + share (largeSquare L) X + cellSum L R X := by
  let E := fun p => largeSquare L p ∨ smallCells L R p
  have cmp := share_distance (A:=fun p => B (fun j => Occurs (forms j) p))
    (B:=fun p => B (fun j => Mask (forms j) (modulus L R) p)) (E:=E) 11 X (by
      intro p pr big clear
      exact Iff.of_eq (congrArg B (funext fun j => propext (agrees_outside (forms j) (compat j) (onto j) pr big clear))))
  have u := share_or (largeSquare L) (smallCells L R) X
  change share E X ≤ _ at u
  change dist _ _ ≤ 12/X.primeCounting+share E X at cmp
  linarith only [cmp,u,small_share L R X]

#print axioms cellSum_limit
#print axioms agrees_outside
#print axioms joint_mask_error
end
end Arxiv.«2211.10788».FormIndexSupport
