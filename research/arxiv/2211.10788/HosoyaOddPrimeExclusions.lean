import HosoyaOddJointRootLaw
import HosoyaFiniteTowerDensity

/-! Exact exclusion density at every odd prime auxiliary degree. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset Filter Topology PrimaryObstructions DicksonModels Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def excluded (v : Bool → ℕ) : ℝ := if 0<v false ∧ v true=0 then 1 else 0

private theorem has_point {n : ℕ} [NeZero n] (M : Motion n) (b : Bool) :
    0<M.fixedCount b ↔ ∃ i, M.apply b i=i := by simp [Motion.fixedCount,Finset.card_pos,Finset.filter_nonempty_iff]

private theorem prime_weight {l : ℕ} [Fact l.Prime] (M : Motion l) :
    excluded M.fixedCount=(if M.slope=1 ∧ M.source=0 ∧ M.target≠0 then 1 else 0) := by
  have ident : M.fixedCount true=0 ↔ ¬ 0<M.fixedCount true := by omega
  unfold excluded
  congr 1
  apply propext
  rw [ident,has_point,has_point]
  by_cases same : M.slope=1
  · simp [Motion.apply,same]
  · have neq : M.slope.val≠1 := fun h => same (Units.ext h)
    have point : ∃ i, M.apply true i=i := by
      refine ⟨M.target/(1-M.slope.val),?_⟩
      simp only [Motion.apply,if_true]
      field_simp [sub_ne_zero.mpr neq.symm]
      ring
    simp [same,point]

/-- At prime level, a failure requires slope one, zero source shift, and a
nonzero target shift. This gives exactly one over the square of the degree. -/
theorem prime_law {l : ℕ} [Fact l.Prime] : law (n:=l) excluded=1/(l:ℝ)^2 := by
  let w := fun p : (ZMod l)ˣ × ZMod l × ZMod l => if p.1=1 ∧ p.2.1=0 ∧ p.2.2≠0 then (1:ℝ) else 0
  have eq : (∑ M : Motion l, excluded M.fixedCount)=∑ p,w p := by
    simp_rw [prime_weight]
    exact Equiv.sum_comp Motion.coordinates w
  change (∑ M : Motion l, excluded M.fixedCount)/Fintype.card (Motion l)=_
  rw [eq,Fintype.card_congr Motion.coordinates,Fintype.card_prod,Fintype.card_prod,
    ZMod.card_units_eq_totient,ZMod.card,Nat.totient_prime (Fact.out : l.Prime)]
  have S (a : (ZMod l)ˣ) (x : ZMod l) :
      (∑ y : ZMod l, w (a,x,y))= if a=1 ∧ x=0 then ((l-1:ℕ):ℝ) else 0 := by
    by_cases ca : a=1 <;> by_cases cx : x=0
    · simp [w,ca,cx,Finset.sum_ite,Finset.filter_ne',ZMod.card]
    · simp [w,cx]
    · simp [w,ca]
    · simp [w,ca]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,S]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  push_cast [Nat.cast_sub (Fact.out : l.Prime).one_le]
  have nz : (l:ℝ)-1≠0 := by
    have gt : (1:ℝ)<(l:ℝ) := by exact_mod_cast (Fact.out : l.Prime).one_lt
    linarith
  field_simp

theorem exclusion_mean (A : PrimeAverage) {n : ℕ} [NeZero n] (odd : Odd n) :
    Tendsto (fun X => A.avg X (fun p => if fails n p then (1:ℝ) else 0)) atTop (𝓝 (law (n:=n) excluded)) := by
  apply CollisionLaw.mean_of_change A (b:=fun p => excluded (fun b => primeRoots (model ℤ n b) p)) 11 _
    (root_count_mean A odd excluded)
  intro p hp prime
  let : Fact p.Prime := ⟨prime⟩
  unfold excluded fails
  congr 1
  apply propext
  have s := model_roots odd.pos (by omega : p≠11) false
  have t := model_roots odd.pos (by omega : p≠11) true
  simp only [Bool.false_eq_true,if_false,if_true] at s t
  simp only [←s,←t,not_lt,Nat.le_zero]

#print axioms prime_law
#print axioms exclusion_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
