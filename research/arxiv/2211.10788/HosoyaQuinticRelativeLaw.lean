import HosoyaQuinticOldRootWeights

/-! Joint Galois law conditional on the real quadratic root count. -/
namespace Arxiv.«2211.10788».QuinticJointLaw
open Finset Polynomial Erdos478 Erdos478.FrobeniusCounts QuarticTests QuinticTests DicksonModels
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

def quintic (g : Aut K) := weight (fun b => fixed K (model ℤ 5 b) g)

omit [IsGalois ℚ K] in
private theorem real_iff (r : Data K) (g : Aut K) :
    0 < earlier g .five ↔ g (radicalFive r.z)=radicalFive r.z :=
  quad_test g .five 5 _ rfl (radicalFive_sq r.primitive)

/-- For any weight on the earlier tests, the quintic event has weight 2/25
times the part on which the square root of five is rationally fixed. -/
theorem relative_quintic_sum (r : Data K) (sp : ∀ b, (model K 5 b).Splits)
    (old : ∀ i : Test, (form K i).Splits) (W : (Test → ℕ) → ℝ) :
    25*(∑ g : Aut K, W (earlier g)*quintic g) =
      2*(∑ g : Aut K, if 0<earlier g .five then W (earlier g) else 0) := by
  let w := fun g : Aut K => W (earlier g)
  obtain ⟨h,invert,full⟩ := inverse_witness r old
  have half := cyclotomic_half r w h invert (fun g => congrArg W
    (funext (fun i => fixed_left i h g (full i))))
  have hz (g : Aut K) (ng : g ∉ r.cyclo) : quintic g=0 := by
    simp [quintic,weight,(r.fixed_outside g ng true).ne']
  have hin (g : r.cyclo) : quintic g.val=translationWeight (r.translations g) := by
    change (if 0<fixed _ _ _ ∧ fixed _ _ _=0 then _ else _)=(if r.shift g false=0 ∧ r.shift g true≠0 then _ else _)
    simp only [show fixed K (model ℤ 5 true) g.val=0 ↔ ¬0<fixed K (model ℤ 5 true) g.val by omega,
      r.fixed_inside g false,r.fixed_inside g true]
  have restrict (V : Aut K → ℝ) : (∑ g : Aut K, if g r.z=r.z then V g else 0) =
      ∑ g : r.cyclo, V g.val := by
    change (∑ g : Aut K, if g ∈ r.cyclo then V g else 0)=_
    rw [←sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have onlyH : (∑ g, w g*quintic g)=∑ g : r.cyclo, w g.val*translationWeight (r.translations g) := by
    calc
      _ = ∑ g : Aut K, if g r.z=r.z then w g*quintic g else 0 := by
        apply sum_congr rfl; intro g _
        by_cases h : g r.z=r.z
        · rw [if_pos h]
        · rw [if_neg h,hz g h,mul_zero]
      _ = _ := (restrict _).trans (sum_congr rfl (fun g _ => by rw [hin]))
  have trans := weighted_translations r sp W
  rw [restrict] at half
  change 25*(∑ g, w g*quintic g)=2*(∑ g, if 0<earlier g .five then w g else 0)
  simp_rw [real_iff r]
  rw [onlyH]
  change 25*(∑ g : r.cyclo, w g.val*translationWeight (r.translations g))=4*(∑ g : r.cyclo,w g.val) at trans
  linarith

#print axioms relative_quintic_sum
end
end Arxiv.«2211.10788».QuinticJointLaw
