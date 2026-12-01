import HosoyaNormOddLocalMass

/-! The two ramified odd primes use the same local law, conditioned
on their quadratic slope characters. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction NormOrderGaps Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments Filter Topology
open scoped Classical
noncomputable section

def chooseSign (positive : Bool) : ℤ := if positive then 1 else -1
def sectorWeight {q R : ℕ} [Fact q.Prime] (pos : 0<R) (positive : Bool) (M : Motion (q^(3*R))) : ℝ :=
  if Layer.cycloChar (dvd_pow_self q (by omega : 3*R≠0)) M.slope=chooseSign positive then localWeight q R M else 0

theorem odd_sector_mean {q : ℕ} [Fact q.Prime] (odd : Odd q) (A : PrimeAverage) {R : ℕ} (pos : 0<R) (b : Bool) :
    uniform (Motion (q^(3*R))) (sectorWeight pos b)=1/2-(if b then localLoss q R else 0) := by
  let d := dvd_pow_self q (by omega : 3*R≠0)
  let v := localWeight q R
  let w := fun M => slopeChar d M*v M
  have eq : (2:ℝ) • sectorWeight (q:=q) pos b=v+(chooseSign b:ℝ) • w := by
    funext M
    have dich := quadraticChar_dichotomy (unitAt d M.slope).ne_zero
    change Layer.cycloChar d M.slope=1 ∨ Layer.cycloChar d M.slope= -1 at dich
    rcases dich with h|h <;> cases b <;> simp [Pi.smul_apply,Pi.add_apply,smul_eq_mul,sectorWeight,
      chooseSign,v,w,slopeChar,h] <;> ring
  have avg := congrArg (uniform (Motion (q^(3*R)))) eq
  rw [map_smul,map_add,map_smul] at avg
  have zero := signed_local odd A pos
  change uniform _ w= -localLoss q R at zero
  have ordinary := ordinary_local odd A R
  change uniform _ v=1-localLoss q R at ordinary
  rw [zero,ordinary] at avg
  cases b <;> simp [chooseSign,smul_eq_mul] at avg ⊢ <;> linarith

def beta (q : ℕ) : ℝ := 1-fullMass q-(if q%4=3 then gapMass q else 0)

theorem local_limit {q : ℕ} (pr : q.Prime) : Tendsto (fun R => 1-localLoss q R) atTop (𝓝 (beta q)) := by
  have grow : Tendsto (fun R : ℕ => 3*R) atTop atTop := tendsto_atTop.mpr
    (fun b => (eventually_ge_atTop b).mono (fun _ h => by omega))
  have base := (truncMass_tendsto pr).comp grow
  have gap := box_limit pr
  by_cases yes : q%4=3
  · simpa [localLoss,beta,yes,Function.comp_def,sub_add_eq_sub_sub] using
      (tendsto_const_nhds.sub base).sub gap
  · simpa [localLoss,beta,yes,Function.comp_def] using tendsto_const_nhds.sub base

#print axioms odd_sector_mean
#print axioms local_limit
end
end Arxiv.«2211.10788».NormEuler
