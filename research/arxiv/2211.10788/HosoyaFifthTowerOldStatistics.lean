import HosoyaFifthTowerWeightedLaw
import HosoyaQuinticRelativeLaw

/-! Weight all higher fifth-power exclusions by arbitrary statistics of the
seven earlier quadratic, cubic and quartic tests. -/
namespace Arxiv.«2211.10788».FifthTowerJoint
open Polynomial Finset MulAction Erdos478 Erdos478.FrobeniusCounts
open QuarticTests QuinticTests QuinticJointLaw DicksonModels
open scoped Classical
noncomputable section
variable {e : ℕ} {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (L : FifthTower.Layer K e)

omit [IsGalois ℚ K] in
private theorem power_preserves (h g : Aut K) : earlier (h^24*g)=earlier g := by
  funext i
  let Y := rootType K (form ℤ i)
  have small : Nat.card Y≤4 := calc
    _ ≤ ((form ℤ i).map (Int.castRingHom ℚ)).natDegree := ncard_rootSet_le _ _
    _ ≤ (form ℤ i).natDegree := natDegree_map_le
    _ = size i := form_degree _ _
    _ ≤ 4 := by cases i <;> decide
  have eq : fixedBy Y (h^24*g)=fixedBy Y g := by
    ext x
    simp only [mem_fixedBy,mul_smul,pow24_smul small]
  exact congrArg Nat.card (congrArg (fun s : Set Y => (s : Type _)) eq)

include L in
/-- The previous seven root counts interact with every layer only through
the square root of five. The conditional weight is 2/(25·125^e). -/
theorem old_layer_sum (sp : ∀ b, (model K 5 b).Splits) (old : ∀ i, (form K i).Splits)
    (W : (Test → ℕ) → ℝ) :
    25*(125:ℝ)^e*(∑ g : Aut K,W (earlier g)*lawAt e g)=
      2*(∑ g : Aut K,if 0<earlier g .five then W (earlier g) else 0) := by
  let w := fun g : Aut K => W (earlier g)
  have base := weighted_layer L sp w (by decide : Nat.Coprime 5 24)
    (fun h g => congrArg W (power_preserves h g))
  obtain ⟨h,inv,full⟩ := inverse_witness L.first old
  have half := cyclotomic_half L.first w h inv (fun g => congrArg W
    (funext (fun i => fixed_left i h g (full i))))
  have restrict : (∑ g : Aut K, if g L.first.z=L.first.z then w g else 0) =
      ∑ g : L.first.cyclo, w g.val := by
    change (∑ g : Aut K, if g∈L.first.cyclo then w g else 0)=_
    rw [←sum_filter]
    exact sum_subtype _ (by simp) _
  have real (g : Aut K) : 0<earlier g .five ↔ g (radicalFive L.first.z)=radicalFive L.first.z :=
    quad_test g .five 5 _ rfl (radicalFive_sq L.first.primitive)
  rw [restrict] at half
  simp_rw [real]
  change 25*(125:ℝ)^e*(∑ g,w g*lawAt e g)=_
  change _=∑ g,if g (radicalFive L.first.z)=radicalFive L.first.z then w g else 0 at half
  linarith only [base,half]

#print axioms old_layer_sum
end
end Arxiv.«2211.10788».FifthTowerJoint
