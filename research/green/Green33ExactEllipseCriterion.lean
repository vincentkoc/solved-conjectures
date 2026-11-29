import Green33ArbitraryConicDirections
import Green33PrimeEllipseLifts

/-! The same cyclic endpoint is equivalent to exact covers of all directions
entirely on nonsplit ellipses. -/

open Finset Filter Green33StrictReduction Green33Hyperbola
open scoped Topology Classical

namespace Green33AffineSecants

def ExactEllipseDirections : Prop :=
  ∃ Q : ℕ → PrimePeriod, Tendsto (fun n => (Q n).period.val) atTop atTop ∧
    ∃ P : (n : ℕ) → Finset (PrimeField (Q n).period × PrimeField (Q n).period),
      Tendsto (fun n => ((P n).card:ℝ)/Real.sqrt (((Q n).period:ℝ)+1)) atTop (𝓝 (Real.sqrt 2)) ∧
      ∀ n, ∃ D : PrimeField (Q n).period, (∀ t, t^2≠D) ∧ directions (P n)=univ ∧
        ∀ z∈P n, z.1^2-D*z.2^2=1

theorem green_to_ellipses (h : OrdinaryLimit) : ExactEllipseDirections := by
  classical
  have W (n : ℕ) : ∃ Q : PrimePeriod, n ≤ Q.period.val ∧
      ∃ P : Finset (PrimeField Q.period × PrimeField Q.period),
        (∃ D : PrimeField Q.period, (∀ t,t^2≠D) ∧ directions P=univ ∧ ∀ z∈P,z.1^2-D*z.2^2=1) ∧
        |(P.card:ℝ)/Real.sqrt ((Q.period:ℝ)+2)-Real.sqrt 2|<1/((n:ℝ)+1) := by
    let ε := 1/((n:ℝ)+1)
    have he : 0<ε := by dsimp [ε];positivity
    obtain ⟨M,A,full,near⟩ := ((ordinary_iff_strict.mp h) (ε/2) (half_pos he)).exists
    obtain ⟨L,large⟩ := eventually_atTop.mp (seed_prime_ellipses full (ε/2) (half_pos he))
    obtain ⟨Q,big,_,dvd⟩ := prime_ellipse_multiple M (max L (Nat.succPNat n))
    obtain ⟨D,ns,P,cov,on,hp⟩ := large Q.period ((le_max_left ..).trans big) dvd Q.prime
    have hn : n≤Q.period.val := (Nat.le_succ n).trans ((le_max_right L (Nat.succPNat n)).trans big)
    refine ⟨Q,hn,P,⟨D,ns,cov,on⟩,?_⟩
    exact (abs_sub_le _ ((A.card:ℝ)/Real.sqrt M) _).trans_lt
      ((add_lt_add hp near).trans_eq (add_halves ε))
  choose Q big P full near using W
  have grow := tendsto_atTop_mono big tendsto_id
  let q (n : ℕ) : ℕ+ := ⟨(Q n).period.val+1,by omega⟩
  have grow' : Tendsto (fun n => (q n).val) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ _) grow
  have norm := sqrt_normalization (N:=q) grow' (fun n => ((P n).card:ℝ)) (Real.sqrt 2)
  have lim : Tendsto (fun n => ((P n).card:ℝ)/Real.sqrt (((Q n).period:ℝ)+2)) atTop (𝓝 (Real.sqrt 2)) := by
    apply (tendsto_iff_dist_tendsto_zero).mpr
    simpa only [Real.dist_eq] using squeeze_zero (fun n => abs_nonneg _)
      (fun n => (near n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have rhs (n : ℕ) : (q n:ℝ)+1=((Q n).period:ℝ)+2 := by dsimp [q];push_cast;ring
  have lhs (n : ℕ) : (q n:ℝ)=((Q n).period:ℝ)+1 := by dsimp [q];push_cast;rfl
  simp_rw [rhs,lhs] at norm
  exact ⟨Q,grow,P,norm.mpr lim,full⟩

theorem ellipses_to_conics (h : ExactEllipseDirections) : AlmostConicDirections := by
  classical
  obtain ⟨Q,grow,P,sz,allP⟩ := h
  choose D ns cov on using allP
  let C (n : ℕ) : Equation (PrimeField (Q n).period) := ⟨1,0,-D n,0,0,-1⟩
  refine ⟨Q,grow,P,C,fun _ => Or.inl one_ne_zero,sz,?_,?_⟩
  · have clean (n : ℕ) : (C n).outside (Q n).period (P n)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hits : v∈P n ∧ (C n).eval v≠0 := by simpa only [Equation.outside,mem_filter] using hv
      obtain ⟨hp,off⟩ := hits
      apply off
      dsimp [C,Equation.eval]
      linear_combination on n v hp
    simp [clean]
  · simp [cov]

theorem green_iff_exact_ellipse_directions : OrdinaryLimit ↔ ExactEllipseDirections :=
  ⟨green_to_ellipses,fun h => conics_to_green (ellipses_to_conics h)⟩

end Green33AffineSecants

#print axioms Green33AffineSecants.green_to_ellipses
#print axioms Green33AffineSecants.ellipses_to_conics
#print axioms Green33AffineSecants.green_iff_exact_ellipse_directions
