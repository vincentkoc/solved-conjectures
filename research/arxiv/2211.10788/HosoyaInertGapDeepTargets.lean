import HosoyaInertGapBoxes
import HosoyaSymmetricTowerMass

/-! A discarded deep gap forces a full target fibre. Its density follows
from the same odd affine root law by interchanging the two translations. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open Filter Finset Topology OddHosoyaAction HosoyaCoindexFibres AlmostPrimeSupport
open DicksonModels Erdos478 Erdos478.RootMoments Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def deep (n p : ℕ) := primeRoots (model ℤ n true) p=n
def deepMass (n : ℕ) : ℝ := 1/((n:ℝ)*n.totient)

theorem deep_mean (A : PrimeAverage) {n : ℕ} (odd : Odd n) :
    Tendsto (fun X => A.avg X (fun p => if deep n p then (1:ℝ) else 0))
      atTop (𝓝 (deepMass n)) := by
  let : NeZero n := ⟨odd.pos.ne'⟩
  let w := fun v : Bool → ℕ => if v true=n then (1:ℝ) else 0
  have law := root_count_mean A odd w
  have prob : OddHosoyaAction.law (n:=n) w=OddHosoyaAction.law (n:=n) (statistic n false) := by
    let s := fun M : Motion n => statistic n false M.fixedCount
    change (∑ M : Motion n, w M.fixedCount)/_= (∑ M : Motion n,s M)/_
    have eq (M : Motion n) : w M.fixedCount=s (exchange n M) := by
      simp only [w,s,statistic,Bool.false_eq_true,false_implies,and_true]
      rfl
    simp_rw [eq,Equiv.sum_comp]
  rw [prob,affine_probability] at law
  simp only [Bool.false_eq_true,if_false] at law
  apply law.congr
  intro X
  congr 1
  funext p
  unfold w deep
  split_ifs <;> rfl

theorem deep_zero {q : ℕ} (qp : q.Prime) :
    Tendsto (fun R : ℕ => deepMass (q^R)) atTop (𝓝 0) := by
  have grow := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast qp.one_lt : 1<(q:ℝ))
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop grow
  apply squeeze_zero (fun R => by dsimp [deepMass];positivity) _ lim
  intro R
  have phi : (1:ℝ)≤(q^R).totient := by exact_mod_cast (Nat.totient_pos.mpr (pow_pos qp.pos R))
  have pos : (0:ℝ)<(q:ℝ)^R := pow_pos (by exact_mod_cast qp.pos) R
  unfold deepMass
  push_cast
  exact one_div_le_one_div_of_le pos (le_mul_of_one_le_right pos.le phi)

#print axioms deep_mean
#print axioms deep_zero
end
end Arxiv.«2211.10788».NormOrderGaps
