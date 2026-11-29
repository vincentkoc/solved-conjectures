import HosoyaQuinticTranslationLaw
import HosoyaQuarticExclusionDensity

/-! Exact relative prime density of the fifth-degree preimage exclusion. -/
namespace Arxiv.«2211.10788».QuinticTests
open Polynomial Finset Filter Topology DicksonModels PrimaryObstructions
open Erdos478 Erdos478.FrobeniusCounts Erdos478.CollisionLaw Erdos478.RootMoments
open scoped Classical
noncomputable section
local instance : Normal ℚ QuinticField := SplittingField.instNormal commonPoly

theorem cyclotomic_index (r : Data QuinticField) : r.cyclo.index=4 := by
  have orbit : MulAction.orbit (Aut QuinticField) r.z = ↑(primitiveRoots 5 QuinticField) := by
    ext x
    rw [Finset.mem_coe,mem_primitiveRoots (by decide)]
    constructor
    · rintro ⟨g,rfl⟩
      exact r.primitive.map_of_injective (f:=g.toRingHom) g.injective
    · intro hx
      apply (Normal.minpoly_eq_iff_mem_orbit QuinticField).mp
      rw [←cyclotomic_eq_minpoly_rat hx (by decide),←cyclotomic_eq_minpoly_rat r.primitive (by decide)]
  rw [Data.cyclo,MulAction.index_stabilizer,orbit,Set.ncard_coe_finset,r.primitive.card_primitiveRoots]
  decide

def weight (v : Bool → ℕ) : ℝ := if 0<v false ∧ v true=0 then 1 else 0

private def groupWeight (g : Aut QuinticField) : ℝ :=
  weight (fun b => fixed QuinticField (model ℤ 5 b) g)

def translationWeight (q : Data.Pair) : ℝ := if q.toAdd.1=0 ∧ q.toAdd.2≠0 then 1 else 0

theorem pair_mean : uniform Data.Pair translationWeight=4/25 := by
  change (∑ q : ZMod 5 × ZMod 5, if q.1=0 ∧ q.2≠0 then (1:ℝ) else 0) /
    Fintype.card (ZMod 5 × ZMod 5)=_
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [ZMod.card,Nat.cast_mul,Nat.cast_ofNat]
  norm_num [Finset.sum_ite]
  exact_mod_cast (by decide +kernel :
    (∑ x : ZMod 5, (univ.filter (fun y : ZMod 5 => x=0 ∧ y≠0)).card)=4)

theorem fixed_mean : uniform (Aut QuinticField) groupWeight=1/25 := by
  let r := Classical.choice data_exists
  have within (h : r.cyclo) : groupWeight h.val=translationWeight (r.translations h) := by
    change (if 0<fixed _ _ _ ∧ fixed _ _ _=0 then _ else _)=(if r.shift h false=0 ∧ r.shift h true≠0 then _ else _)
    simp only [show fixed QuinticField (model ℤ 5 true) h.val=0 ↔ ¬0<fixed QuinticField (model ℤ 5 true) h.val by omega,
      r.fixed_inside h false,r.fixed_inside h true]
  have outside (g : Aut QuinticField) (ng : g ∉ r.cyclo) : groupWeight g=0 := by
    have pos := r.fixed_outside g ng true
    simp [groupWeight,weight,pos.ne']
  have restr : (∑ g, groupWeight g)= ∑ h : r.cyclo, groupWeight h.val := by
    calc
      _ = ∑ g ∈ univ.filter (· ∈ r.cyclo), groupWeight g := by
        rw [Finset.sum_filter]; exact sum_congr rfl fun g _ => by by_cases h : g ∈ r.cyclo <;> simp [h,outside g]
      _ = _ := Finset.sum_subtype _ (by simp) _
  have sumH := (LowGapAction.quotient_mean r.translations r.translations_surjective translationWeight).trans pair_mean
  change (∑ h : r.cyclo,translationWeight (r.translations h)) / Fintype.card r.cyclo=4/25 at sumH
  have size := r.cyclo.index_mul_card
  rw [cyclotomic_index,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at size
  change (∑ g,groupWeight g) / Fintype.card (Aut QuinticField)=_
  rw [restr,←size,Nat.cast_mul,Nat.cast_ofNat]
  simp_rw [within]
  rw [mul_comm (4:ℝ),←div_div,sumH]
  norm_num

theorem model_good (b : Bool) :
    Good (model ℤ 5 b) ∧ ((model ℤ 5 b).map (Int.castRingHom QuinticField)).Splits := by
  have hd := model_degree ℤ (by decide : 0<5) b
  exact ⟨⟨hd.monic,by rw [hd.natDegree_eq]; decide,by rw [model_map]; exact model_separable (by decide) b⟩,
    by rw [model_map]; exact model_splits b⟩

theorem quintic_mean (A : PrimeAverage) :
    Tendsto (fun X => A.avg X (fun p => if fails 5 p then (1:ℝ) else 0)) atTop (𝓝 (1/25)) := by
  have law := observable_mean A (model ℤ 5) QuinticField model_good weight
  rw [←fixed_mean]
  apply mean_of_change A (b:=fun p => weight (fun b => primeRoots (model ℤ 5 b) p)) 11 _ law
  intro p hp pr
  let : Fact p.Prime := ⟨pr⟩
  have test (b : Bool) := model_roots (p:=p) (n:=5) (by decide) (by omega) b
  have ht := test true
  have hs := test false
  simp only [if_true,if_false,Bool.false_eq_true] at ht hs
  simp only [weight,fails,←hs,←ht,Nat.not_lt,nonpos_iff_eq_zero]

theorem quintic_of_pit (pit : GapDensity.DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter (fails 5)).card:ℝ)/X.primeCounting)
      atTop (𝓝 (1/25)) := by
  apply (quintic_mean (GapDensity.countingAverage pit)).congr
  intro X
  change (X.primeCounting:ℝ)⁻¹*(∑ p ∈ X.primesLE, if fails 5 p then (1:ℝ) else 0)=_
  rw [←sum_filter,div_eq_inv_mul]
  simp

#print axioms cyclotomic_index
#print axioms pair_mean
#print axioms fixed_mean
#print axioms quintic_mean
#print axioms quintic_of_pit
end
end Arxiv.«2211.10788».QuinticTests
