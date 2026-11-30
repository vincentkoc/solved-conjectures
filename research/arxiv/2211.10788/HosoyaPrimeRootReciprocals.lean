import Erdos478GaloisObservables

/-! Above every cutoff, prime roots of a monic irreducible polynomial supply a fixed amount of reciprocal mass. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Polynomial Finset Filter Topology Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def rootPrime (A : ℤ[X]) (p : ℕ) := p.Prime ∧ ∃ y : ZMod p, A.eval₂ (Int.castRingHom _) y=0

theorem reciprocal_block (A : ℤ[X]) (mon : A.Monic) (irr : Irreducible (A.map (algebraMap ℤ ℚ))) (B : ℕ) :
    ∃ S : Finset ℕ, (∀ p∈S, B < p ∧ rootPrime A p) ∧
      1≤(2*A.natDegree:ℝ)*(∑ p∈S,(p:ℝ)⁻¹) := by
  let f (p : ℕ) : ℝ := if B < p ∧ rootPrime A p then roots A p else 0
  have change' := mertensAverage.finite_change (a:=f) (b:=roots A) B (by
    intro p hp pr
    by_cases hr : ∃ y : ZMod p,A.eval₂ (Int.castRingHom _) y=0
    · simp [f,rootPrime,hp,pr,hr]
    · have empty : IsEmpty (RootPairs.solutions A (ZMod p)) := ⟨fun y => hr ⟨y.val,y.property⟩⟩
      simp [f,rootPrime,hr,RootMoments.roots])
  have lim := change'.add (first_mean mertensAverage A mon irr)
  simp only [sub_add_cancel,zero_add] at lim
  obtain ⟨X,hX,high⟩ := (eventually_ge_atTop 2 |>.and (lim.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1))).exists
  let S := X.primesLE.filter (fun p => B < p ∧ rootPrime A p)
  refine ⟨S,fun p hp => (mem_filter.mp hp).2,?_⟩
  have lx : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  change 1/2 < (∑ p∈X.primesLE,f p*Real.log p/p)/Real.log X at high
  have bound : (∑ p∈X.primesLE,f p*Real.log p/p) ≤
      ∑ p∈X.primesLE,if B < p ∧ rootPrime A p then ((A.natDegree:ℝ)*Real.log X)*(p:ℝ)⁻¹ else 0 := by
    apply sum_le_sum;intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    by_cases h : B < p ∧ rootPrime A p
    · simp only [f,if_pos h,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have num : roots A p≤(A.natDegree:ℝ) := by
        change (primeRoots A p:ℝ)≤(A.natDegree:ℝ)
        exact_mod_cast primeRoots_le mon pr
      have ll : Real.log p≤Real.log X := Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast le)
      exact mul_le_mul num ll (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    · simp [f,h]
  rw [←sum_filter,←mul_sum] at bound
  have high' := (lt_div_iff₀ lx).mp high
  change _ ≤ ((A.natDegree:ℝ)*Real.log X)*∑ p∈S,(p:ℝ)⁻¹ at bound
  have scaled : (1/2:ℝ)*Real.log X < ((A.natDegree:ℝ)*(∑ p∈S,(p:ℝ)⁻¹))*Real.log X :=
    (high'.trans_le bound).trans_eq (by ring)
  have result := (lt_of_mul_lt_mul_right scaled lx.le)
  linarith

#print axioms reciprocal_block
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
