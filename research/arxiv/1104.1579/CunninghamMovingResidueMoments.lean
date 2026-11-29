import CunninghamMovingSiteMoments
import CunninghamLocalSiteMoments
import CunninghamPrimeModelMoments

/-! Even moments for one root at each selected prime, uniformly in the roots. -/
namespace CunninghamChain.OrbitConcentration
open Finset Real OrbitMoments PrivateFactors
open scoped Classical
noncomputable section

def singletonTest (a : (q : ℕ)→ZMod q) (q : ℕ) : Finset (ZMod q) := {a q}

theorem residue_model_moment (S : Finset ℕ) [∀ q : S,NeZero (q:ℕ)] (a : (q : ℕ)→ZMod q)
    (unit : ∀ q∈S,IsUnit (a q)) (K : ℕ) {L : ℝ} (lp : 1≤L) (ml : mass S≤L) :
    unitAverage S (fun ω => (unitScore S (singletonTest a) ω-mass S)^(2*K)) ≤
      (2*exp 1*(2*K).factorial)*L^K := by
  let Y (q : S) (u : (ZMod (q:ℕ))ˣ) := (if (u:ZMod (q:ℕ))=a q then (1:ℝ) else 0)-invPhi q
  have data (q : S) : (∑ z,unitWeight S q z*Y q z)=0 ∧
      (∑ z,unitWeight S q z*(Y q z)^2)=invPhi q-(invPhi q)^2 := by
    have h := increment_moments (fun _ : Unit => a q) (fun _ => unit _ q.2)
      (fun _ _ _ => Subsingleton.elim ..) (fun _ => (1:ℝ))
    simpa [Y,unitWeight,invPhi,increment,localValue] using h
  have scaled := bounded_even_moment (unitWeight S) Y (fun q z => by unfold unitWeight;positivity) (fun q => by
    have pos := Nat.totient_pos.mpr (NeZero.pos (q:ℕ))
    simp [unitWeight,ZMod.card_units_eq_totient,pos.ne']) (fun q => (data q).1) (fun q z => by
      have pos := Nat.totient_pos.mpr (NeZero.pos (q:ℕ))
      have up : invPhi q≤1 := (div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast pos)
      have nn : 0≤ invPhi q := by unfold invPhi;positivity
      dsimp [Y]
      split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩) K lp (by
        apply le_trans _ ml
        change (∑ q : S,∑ z,unitWeight S q z*Y q z^2)≤_
        rw [show mass S=∑ q : S,invPhi q from (sum_coe_sort S (fun q => invPhi q)).symm]
        exact sum_le_sum fun q _ => ((data q).2.le.trans (sub_le_self _ (sq_nonneg _))))
  have decomp (ω : UnitDraw S) : unitScore S (singletonTest a) ω-mass S=∑ q : S,Y q (ω q) := by
    rw [show mass S=∑ q : S,invPhi q from (sum_coe_sort S (fun q => invPhi q)).symm]
    simp only [Y,unitScore,singletonTest,mem_singleton,sum_sub_distrib]
  simp_rw [decomp]
  exact scaled

#print axioms residue_model_moment
end
end CunninghamChain.OrbitConcentration
