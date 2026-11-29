import HosoyaQuinticJointAveraging
import HosoyaQuinticJointHalving
import HosoyaQuinticExclusionDensity

/-! Factor the quintic exclusion against every statistic of the seven earlier root counts. -/
namespace Arxiv.«2211.10788».QuinticJointLaw
open Finset Polynomial MulAction Erdos478 Erdos478.FrobeniusCounts
open QuarticTests QuinticTests DicksonModels
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

def earlier (g : Aut K) (i : Test) := fixed K (form ℤ i) g

omit [IsGalois ℚ K] in
private theorem earlier_pow_left (h g : Aut K) : earlier (h^24*g)=earlier g := by
  funext i
  let Y := rootType K (form ℤ i)
  have small : Nat.card Y ≤ 4 := calc
    _ ≤ ((form ℤ i).map (Int.castRingHom ℚ)).natDegree := ncard_rootSet_le _ _
    _ ≤ (form ℤ i).natDegree := natDegree_map_le
    _ = size i := form_degree _ _
    _ ≤ 4 := by cases i <;> decide
  have eq : fixedBy Y (h^24*g)=fixedBy Y g := by
    ext x
    simp only [mem_fixedBy,mul_smul,pow24_smul small]
  change Nat.card (fixedBy Y (h^24*g))=Nat.card (fixedBy Y g)
  rw [eq]

private theorem pair_pow (q : Data.Pair) : (q^4)^24=q := by
  exact (by decide +kernel : ∀ a : Data.Pair, (a^4)^24=a) q

/-- On the fifth cyclotomic stabilizer the two translation coordinates are uniform,
even with any weight on all seven earlier root counts. -/
theorem weighted_translations (r : Data K) (sp : ∀ b, (model K 5 b).Splits)
    (W : (Test → ℕ) → ℝ) :
    25*(∑ g : r.cyclo, W (earlier g.val)*translationWeight (r.translations g))=
      4*(∑ g : r.cyclo, W (earlier g.val)) := by
  have lifts (q : Data.Pair) : ∃ h : r.cyclo, r.translations h=q ∧
      ∀ g : r.cyclo, W (earlier (h*g).val)=W (earlier g.val) := by
    obtain ⟨h,eq⟩ := r.translations_surjective_of_splits sp q
    refine ⟨(h^4)^24,by rw [map_pow,map_pow,eq,pair_pow],?_⟩
    intro g
    apply congrArg W
    exact earlier_pow_left (h.val^4) g.val
  have eq := weighted_quotient r.translations (fun g => W (earlier g.val)) translationWeight lifts
  have card : Fintype.card Data.Pair=25 := by change Fintype.card (ZMod 5 × ZMod 5)=25; rw [Fintype.card_prod,ZMod.card]
  have count := pair_mean
  change (∑ q, translationWeight q)/(Fintype.card Data.Pair:ℝ)=4/25 at count
  rw [card] at count eq
  norm_num at count eq
  rw [show (∑ q, translationWeight q)=4 by linarith] at eq
  linarith

#print axioms weighted_translations
end
end Arxiv.«2211.10788».QuinticJointLaw
