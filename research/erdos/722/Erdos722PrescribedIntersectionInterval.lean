import Erdos722CriticalOverlapPoisson

/-! A uniform interval of realizable intersection sizes for every pair of prescribed designs. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap ProbabilityTheory
noncomputable section

theorem critical_atom_positive {t : ℕ} (ht : 0<t) (j : ℕ) : 0<poissonAtom (criticalRate t) j := by
  have pos := (critical_rate_half ht).1
  unfold poissonAtom
  positivity

theorem critical_atom_antitone {t : ℕ} (ht : 0<t) : Antitone (poissonAtom (criticalRate t)) := by
  apply antitone_nat_of_succ_le
  intro j
  have rate := critical_rate_half ht
  have step : ((j:ℝ)+1)*poissonAtom (criticalRate t) (j+1)=criticalRate t*poissonAtom (criticalRate t) j := by
    unfold poissonAtom
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
    have nz : (j:ℝ)+1≠0 := by positivity
    have fac : (j.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  calc
    _ ≤ ((j:ℝ)+1)*poissonAtom (criticalRate t) (j+1) := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (critical_atom_positive ht (j+1)).le]
    _ = _ := step
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_right (show criticalRate t≤1 by linarith only [rate.2]) (critical_atom_positive ht j).le

theorem critical_single_atom {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) (ht : 0<t)
    (large : 8*t≤v) (quadratic : 2*t^2≤v) (j : ℕ) :
    (v:ℝ)*|relabellingAtom D T j-poissonAtom (criticalRate t) j|≤poissonErrorConstant t := by
  let q := relabellingAtom D T
  let p := poissonAtom (criticalRate t)
  have hp : HasSum p 1 := hasSum_one_poissonMeasure ⟨criticalRate t,(critical_rate_half ht).1.le⟩
  have summ : Summable (fun i => |q i-p i|) := by
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ ((relabellingAtom_hasSum D T).summable.add hp.summable)
    intro i
    simpa only [abs_of_nonneg (show 0≤q i from relabellingAtom_nonneg D T i),
      abs_of_nonneg (show 0≤p i from (critical_atom_positive ht i).le)] using abs_sub (q i) (p i)
  apply le_trans _ (critical_overlap_poisson d e ht large quadratic)
  exact mul_le_mul_of_nonneg_left (summ.le_tsum j (fun _ _ => abs_nonneg _)) (by positivity)

theorem prescribed_intersection_interval {v t J : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) (ht : 0<t)
    (large : 8*t≤v) (quadratic : 2*t^2≤v)
    (enough : 2*poissonErrorConstant t≤(v:ℝ)*poissonAtom (criticalRate t) J) :
    ∀ j≤J, poissonAtom (criticalRate t) j/2≤relabellingAtom D T j ∧
      ∃ g : Perm (Fin v),common D T g=j := by
  intro j hj
  have mono := critical_atom_antitone ht hj
  have vp : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have err : |relabellingAtom D T j-poissonAtom (criticalRate t) j|≤poissonErrorConstant t/v :=
    (le_div_iff₀ vp).2 (by rw [mul_comm]; exact critical_single_atom d e ht large quadratic j)
  have lower := (abs_le.mp err).1
  have thresh : poissonErrorConstant t/(v:ℝ)≤poissonAtom (criticalRate t) j/2 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0<v by omega) : (0:ℝ)<v)).2
    nlinarith only [enough,mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) (sub_nonneg.mpr mono)]
  have half : poissonAtom (criticalRate t) j/2≤relabellingAtom D T j := by linarith
  refine ⟨half,?_⟩
  by_contra! none
  have empty : relabellingAtom D T j=0 := by simp [relabellingAtom,histogram,none]
  linarith only [half,empty,critical_atom_positive ht j]

#print axioms critical_atom_positive
#print axioms critical_atom_antitone
#print axioms critical_single_atom
#print axioms prescribed_intersection_interval
end
end Erdos722.PoissonOverlap