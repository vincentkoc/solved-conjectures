import HosoyaOddDivisorActions

/-! Joint distributions of Dickson root statistics attached to divisors of one odd modulus. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset Filter Topology DicksonModels Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

/-- A layer supplies every root of each of its two trace polynomials. -/
theorem Layer.model_splits {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ} [NeZero d]
    (L : Layer K d) (b : Bool) : (model K d b).Splits := by
  let P := model K d b
  have md := model_degree K (NeZero.pos d) b
  let f (i : ZMod d) : {x // x∈P.roots.toFinset} :=
    ⟨L.node b i,Multiset.mem_toFinset.mpr ((mem_roots md.monic.ne_zero).mpr (L.node_root b i))⟩
  have inj : Function.Injective f := fun _ _ h => L.node_injective b (congrArg Subtype.val h)
  have count := Fintype.card_le_of_injective f inj
  change P.Splits
  rw [splits_iff_card_roots]
  refine le_antisymm (card_roots' _) ?_
  have lower : d≤P.roots.toFinset.card := by simpa [f] using count
  exact md.natDegree_eq.trans_le (lower.trans (Multiset.toFinset_card_le _))

/-- Reducing the same uniform motion supplies the ordinary Frobenius statistics
for all chosen divisor degrees at once, including repeated and noncoprime degrees. -/
theorem divisor_root_mean (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n)
    {ι : Type*} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)] (hd : ∀ i, d i∣n)
    (w : (ι × Bool → ℕ) → ℝ) :
    Tendsto (fun X => A.avg X (fun p => w (fun i => primeRoots (model ℤ (d i.1) i.2) p))) atTop
      (𝓝 (uniform (Motion n) (fun M => w (fun i => (M.reduce (hd i.1)).fixedCount i.2)))) := by
  let : NumberField (FieldAt n) := ⟨⟩
  let : IsGalois ℚ (FieldAt n) := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let L := Classical.choice (layer_exists (field_splits odd.pos))
  let form (i : ι × Bool) := model ℤ (d i.1) i.2
  have pos (i : ι) : 0<d i := Nat.pos_of_dvd_of_pos (hd i) odd.pos
  let low (i : ι) := L.atDivisor (Nat.div_mul_cancel (hd i))
  have good (i : ι × Bool) : CollisionLaw.Good (form i) ∧ ((form i).map (Int.castRingHom (FieldAt n))).Splits := by
    refine ⟨⟨(model_degree ℤ (pos _) _).monic,(model_degree ℤ (pos _) _).natDegree_eq.symm ▸ pos _,
      by dsimp only [form]; rw [model_map]; exact model_separable (pos _) _⟩,?_⟩
    dsimp only [form]; rw [model_map]
    exact (low i.1).model_splits _
  have mean := observable_mean A form (FieldAt n) good w
  have fixed_eq (g : Aut (FieldAt n)) (i : ι × Bool) :
      fixed (FieldAt n) (form i) g=((L.action g).reduce (hd i.1)).fixedCount i.2 := by
    exact ((low i.1).fixed_count g i.2).trans (congrArg (fun M => M.fixedCount i.2)
      (L.action_reduce (Nat.div_mul_cancel (hd i.1)) (hd _) g))
  simp_rw [fixed_eq] at mean
  exact (LowGapAction.quotient_mean L.action (L.action_surjective odd)
    (fun M => w (fun i => (M.reduce (hd i.1)).fixedCount i.2))) ▸ mean

#print axioms Layer.model_splits
#print axioms divisor_root_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
