import HosoyaOddFullAffineImage
import HosoyaOddRadicalNormalFields
import Erdos478UniformQuotientLaw

/-! The full joint law of the two Dickson root counts at each odd level. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset Filter Topology DicksonModels Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def Motion.fixedCount {n : ℕ} [NeZero n] (M : Motion n) (b : Bool) : ℕ :=
  (univ.filter fun i => M.apply b i=i).card

theorem Layer.fixed_count {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n]
    (L : Layer K n) (g : Aut K) (b : Bool) :
    fixed K (model ℤ n b) g=(L.action g).fixedCount b := by
  let e := Equiv.ofBijective (L.indexedRoot b) (L.roots_complete b)
  have same (i : ZMod n) : (L.action g).apply b i=i ↔ e i ∈ MulAction.fixedBy (rootType K (model ℤ n b)) g := by
    rw [MulAction.mem_fixedBy]
    have spec := L.action_spec g b i
    constructor
    · intro h
      exact Subtype.ext (spec.trans (congrArg (L.node b) h))
    · intro h
      exact L.node_injective b (spec.symm.trans (congrArg Subtype.val h))
  have card := Nat.card_congr (e.subtypeEquiv same)
  change Nat.card (MulAction.fixedBy (rootType K (model ℤ n b)) g)=_
  rw [←card]
  simp [Motion.fixedCount,Nat.card_eq_fintype_card,Fintype.card_subtype]

def law {n : ℕ} [NeZero n] (w : (Bool → ℕ) → ℝ) : ℝ :=
  uniform (Motion n) (fun M => w M.fixedCount)

/-- For arbitrary statistics of both root counts, the prime average is the
finite average over a common uniform unit multiplier and two uniform shifts. -/
theorem root_count_mean (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n)
    (w : (Bool → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => w (fun b => primeRoots (model ℤ n b) p))) atTop (𝓝 (law (n:=n) w)) := by
  let : NumberField (FieldAt n) := ⟨⟩
  let : IsGalois ℚ (FieldAt n) := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let L := Classical.choice (layer_exists (field_splits odd.pos))
  have good (b : Bool) : CollisionLaw.Good (model ℤ n b) ∧ ((model ℤ n b).map (Int.castRingHom (FieldAt n))).Splits := by
    refine ⟨⟨(model_degree ℤ odd.pos b).monic,(model_degree ℤ odd.pos b).natDegree_eq.symm ▸ odd.pos,by rw [model_map]; exact model_separable odd.pos b⟩,?_⟩
    rw [model_map]
    cases b
    · exact field_splits odd.pos 4
    · exact field_splits odd.pos 5
  have mean := observable_mean A (model ℤ n) (FieldAt n) good w
  simp_rw [L.fixed_count] at mean
  have same := LowGapAction.quotient_mean L.action (L.action_surjective odd) (fun M => w M.fixedCount)
  unfold law
  rw [←same]
  exact mean

#print axioms Layer.fixed_count
#print axioms root_count_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
