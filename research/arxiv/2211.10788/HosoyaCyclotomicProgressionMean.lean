import HosoyaPrimeProgressionRoots
import Erdos478SeparableRootMean

/-! The mean of the primes equal to one modulo n, from the first cyclotomic root moment. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation
open Erdos478 Erdos478.RootMoments Polynomial Filter Topology
open scoped Classical
noncomputable section

def indicator (P : ℕ→Prop) (p : ℕ) : ℝ := if P p then 1 else 0

theorem progression_mean (A : PrimeAverage) {n : ℕ} (hn : 0<n) :
    Tendsto (fun X => A.avg X (indicator (fun p => n∣p-1)))
      atTop (𝓝 (1/(n.totient:ℝ))) := by
  let f := cyclotomic n ℤ
  have ir : Irreducible (f.map (algebraMap ℤ ℚ)) := by
    rw [show f.map (algebraMap ℤ ℚ)=cyclotomic n ℚ from map_cyclotomic_int ..]
    exact cyclotomic.irreducible_rat hn
  have lim := first_mean A f (cyclotomic.monic ..) ir
  have non : (n.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  apply CollisionLaw.mean_of_change A (b:=(1/(n.totient:ℝ)) • Erdos478.RootMoments.roots f) n
  · intro p large pr
    let : Fact p.Prime := ⟨pr⟩
    simp only [indicator,Pi.smul_apply,smul_eq_mul,RootMoments.roots,RootPairs.solutions,f,
      cyclotomic_residues hn large]
    split_ifs <;> simp_all
  · simpa [map_smul] using lim.const_mul (1/(n.totient:ℝ))

#print axioms progression_mean
end
end Arxiv.«2211.10788».PrimeIndexSeparation
