import HosoyaQuinticRelativeLaw
import HosoyaQuarticExclusionDensity

/-! Among the earlier outcomes, eleven of the 32 sign patterns fix the
square root of five and pass the quadratic and quartic tests. -/
namespace Arxiv.«2211.10788».QuinticJointLaw
open Finset Polynomial Filter Topology QuarticTests Erdos478 Erdos478.FrobeniusCounts
open Erdos478.RootMoments
open Erdos478.CollisionLaw hiding Test
open scoped Classical
noncomputable section
local instance : Normal ℚ FieldOfTests := SplittingField.instNormal productPoly

def clear (xs : Test → ℕ) : ℝ :=
  if cubicEvent xs || quadraticEvent xs || quarticEvent xs then 0 else 1

def realClear (xs : Test → ℕ) : ℝ := if 0<xs .five then clear xs else 0

private def allowed (s : Pattern) : Bool := s 1 && !(quadraticBits s || quarticBits s)

private theorem sign_count : (∑ s : Pattern, if allowed s then (1:ℝ) else 0)=11 := by
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (by decide +kernel : (univ.filter (fun s : Pattern => allowed s)).card=11)

private def noCubic (x y : ℕ) : ℝ := if 0<x ∧ y=0 then 0 else 1

private def F (g : Aut FieldOfTests) (i : Test) := fixed FieldOfTests (form ℤ i) g

private theorem signed_mean :
    uniform (Aut FieldOfTests) (fun g => realClear (F g)) =
      (11/32)*uniform (Aut FieldOfTests) (fun g => noCubic (F g .sourceCubic) (F g .targetCubic)) := by
  let r := Classical.choice radicals_exist
  let T := fun s : Pattern => if allowed s then (1:ℝ) else 0
  have rule := cubic_weighted_patterns r noCubic T
  have size : (∑ s, T s)=11 := sign_count
  dsimp only at rule
  rw [size] at rule
  have point (g : Aut FieldOfTests) : realClear (F g)=
      noCubic (F g .sourceCubic) (F g .targetCubic)*T (r.bits g) := by
    have q := sign_events r g
    have five : decide (0<F g .five)=r.bits g 1 := by
      change decide (0<fixed FieldOfTests (form ℤ .five) g)=decide (g r.u=r.u)
      simp only [quad_test g .five 5 r.u rfl r.hu]
    have pos : 0<F g .five ↔ r.bits g 1=true := by rw [←five,decide_eq_true_eq]
    have cub : noCubic (F g .sourceCubic) (F g .targetCubic) =
        if cubicEvent (F g) then 0 else 1 := by simp [noCubic,cubicEvent]
    change quadraticEvent (F g)=_ ∧ quarticEvent (F g)=_ at q
    simp only [realClear,clear,pos,cub,q.1,q.2]
    unfold T allowed
    cases r.bits g 1 <;> cases cubicEvent (F g) <;> cases quadraticBits (r.bits g) <;>
      cases quarticBits (r.bits g) <;> norm_num
  change (∑ g, realClear (F g))/_=11/32*((∑ g,noCubic _ _)/_)
  simp_rw [point]
  simp only [F]
  rw [rule]
  ring

private theorem good (i : Test) :
    Good (form ℤ i) ∧ ((form ℤ i).map (Int.castRingHom FieldOfTests)).Splits := by
  refine ⟨⟨form_monic _ _,?_,?_⟩,?_⟩
  · rw [form_degree]; cases i <;> decide
  · rw [form_map]; exact form_separable _ _ (rational_regular i)
  · rw [form_map]; exact form_splits i

/-- Relative prime mean of the primes passing all three earlier tests and fixing √5. -/
theorem real_clear_mean (A : PrimeAverage) :
    Tendsto (fun X => A.avg X (fun p => realClear (primeCounts p))) atTop (𝓝 (11/36)) := by
  let W := fun xs : Test → ℕ => noCubic (xs .sourceCubic) (xs .targetCubic)
  have actual := observable_mean A (form ℤ) FieldOfTests good W
  let v := fun (c _q _k : Bool) => if c then (0:ℝ) else 1
  have prime := joint_mean A v
  have law : Tendsto (fun X => A.avg X (outcomes v)) atTop (𝓝 (uniform (Aut FieldOfTests) (fun g => W (F g)))) := by
    apply mean_of_change A (b:=fun p => W (primeCounts p)) 11 _ actual
    intro p hp pr
    let : Fact p.Prime := ⟨pr⟩
    have e := (local_events (p:=p) (by omega)).1
    change (if decide _ then (0:ℝ) else 1)=noCubic _ _
    rw [←e]
    simp [cubicEvent,noCubic]
  have eq := tendsto_nhds_unique law prime
  have cub : uniform (Aut FieldOfTests) (fun g => W (F g))=8/9 := by
    rw [eq]; norm_num [jointTable,signTable,v]
  have signed := signed_mean
  change _=11/32*uniform (Aut FieldOfTests) (fun g => W (F g)) at signed
  rw [cub] at signed
  have num : (11/32:ℝ)*(8/9)=11/36 := by norm_num
  rw [num] at signed
  rw [←signed]
  exact observable_mean A (form ℤ) FieldOfTests good realClear

#print axioms real_clear_mean
end
end Arxiv.«2211.10788».QuinticJointLaw
