import HosoyaProgressionRootModels
import HosoyaProgressionRootAction
import HosoyaOddJointRootLaw
import HosoyaLocalRootCounts

/-! The joint Frobenius root counts for any finite family of offsets. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset Filter Topology Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def Motion.offsetFixed {n : ℕ} [NeZero n] (M : Motion n) (r : ℕ) :=
  (univ.filter fun i => M.offsetIndex r i=i).card

def projectiveCount (n r p : ℕ) :=
  primeRoots (upperIndexPolynomial r n) p + (if p∣lucasFibonacciSum r then 1 else 0)

theorem projectiveCount_eq {p : ℕ} [Fact p.Prime] (n r : ℕ) :
    projectiveCount n r p=upperProjectiveRootCount p r n := by
  rw [upperProjectiveRootCount_affine]
  simp [projectiveCount,primeRoots,RootPairs.solutions,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem Layer.progression_fixed {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n]
    (L : Layer K n) (g : Aut K) (r : ℕ) :
    fixed K (progressionModel r n) g=(L.action g).offsetFixed r := by
  let e := Equiv.ofBijective _ (L.integralNodes_complete r)
  have eq (i : ZMod n) : g (L.integralNode r i)=L.integralNode r ((L.action g).offsetIndex r i) := by
    simp only [Layer.integralNode,map_mul,L.progression_root_action,Int.coe_castRingHom,map_intCast]
  have same (i : ZMod n) : (L.action g).offsetIndex r i=i ↔ e i ∈ MulAction.fixedBy (rootType K (progressionModel r n)) g := by
    rw [MulAction.mem_fixedBy]
    constructor
    · intro h
      exact Subtype.ext ((eq i).trans (congrArg (L.integralNode r) h))
    · intro h
      exact L.integralNode_injective r ((eq i).symm.trans (congrArg Subtype.val h))
  have card := Nat.card_congr (e.subtypeEquiv same)
  change Nat.card (MulAction.fixedBy (rootType K (progressionModel r n)) g)=_
  rw [←card]
  simp [Motion.offsetFixed,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem progression_count_mean (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n)
    {ι : Type*} [Fintype ι] (r : ι → ℕ) (w : (ι → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => w (fun j => projectiveCount n (r j) p))) atTop
      (𝓝 (uniform (Motion n) (fun M => w (fun j => M.offsetFixed (r j))))) := by
  let : NumberField (FieldAt n) := ⟨⟩
  let : IsGalois ℚ (FieldAt n) := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let L := Classical.choice (layer_exists (field_splits odd.pos))
  let form (j : ι) := progressionModel (r j) n
  have h := observable_mean A form (FieldAt n) (fun j => L.progression_model_good (r j)) w
  change Tendsto _ _ (𝓝 (uniform (Aut (FieldAt n)) (fun g => w (fun j => fixed _ (progressionModel (r j) n) g)))) at h
  simp_rw [L.progression_fixed] at h
  rw [←LowGapAction.quotient_mean L.action (L.action_surjective odd) (fun M => w (fun j => M.offsetFixed (r j)))]
  apply CollisionLaw.mean_of_change A (b:=fun p => w (fun j => primeRoots (form j) p))
    (∑ j, lucasFibonacciSum (r j)) _ h
  intro p hp prime
  let : Fact p.Prime := ⟨prime⟩
  congr 1
  funext j
  have le : lucasFibonacciSum (r j) ≤ ∑ k, lucasFibonacciSum (r k) :=
    single_le_sum (f:=fun k => lucasFibonacciSum (r k)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have pos : 0<lucasFibonacciSum (r j) := by
    unfold lucasFibonacciSum
    have := Nat.fib_pos.mpr (show 0<r j+2 by omega)
    omega
  have good : ¬p∣lucasFibonacciSum (r j) := Nat.not_dvd_of_pos_of_lt pos (le.trans_lt hp)
  simp only [projectiveCount,if_neg good,add_zero,form,normalize_prime_count _ odd.pos good]

#print axioms projectiveCount_eq
#print axioms progression_count_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
