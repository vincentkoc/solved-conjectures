import CunninghamJonesEvenTraceApproximation
import CunninghamJonesEvenTraceFactor
import CunninghamJonesEvenTraceGeneric
import CunninghamJonesUniversalQuadraticTest

/-! An unconditional finite parameter interval for Jones's Conjecture 4.1 in every positive even degree. -/
namespace CunninghamChain.JonesEvenTrace
open Polynomial Finset JonesRunge
open scoped Classical
noncomputable section

def constantCutoff (q : ℕ) : ℕ :=
  max (analyticBound q) (obstructionBound (2*q) (truncation q))

theorem irreducible_above_cutoff {q m : ℕ} (positive : 0 < q) (large : constantCutoff q < m) :
    Irreducible ((jonesSumPolynomial m (2*q)).map (Int.castRingHom ℚ)) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero positive.ne'
  let n:=2*(k+1)
  let A:=truncation (k+1)
  have hn : 1<n := by dsimp [n];omega
  have analytic : analyticBound (k+1) < m := (le_max_left ..).trans_lt large
  have cutoff : obstructionBound n A < m := (le_max_right ..).trans_lt large
  obtain ⟨degree,hmon⟩:=jonesSumPolynomial_shape m n
  have mon:=hmon (by omega : 0<n)
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun h => by rw [h,natDegree_one] at degree;omega,?_⟩
  intro H G hm gm fac
  by_contra! proper
  have hdeg:=natDegree_mul hm.ne_zero gm.ne_zero
  rw [fac,degree] at hdeg
  let I:=Fin H.natDegree
  let J:=Fin G.natDegree
  have hc : Fintype.card I ≤ n := by change Fintype.card (Fin H.natDegree) ≤ n;simp;omega
  have dc : Fintype.card (I ⊕ J)=n := by simp [I,J,hdeg]
  let s : Finset (I ⊕ J) := univ.map Function.Embedding.inl
  let u : I:=⟨0,Nat.pos_of_ne_zero proper.1⟩
  let v : J:=⟨0,Nat.pos_of_ne_zero proper.2⟩
  have ne : s.Nonempty:=⟨Sum.inl u,by simp [s]⟩
  have outside : ∃ j, j∉s:=⟨Sum.inr v,by simp [s]⟩
  have degA : A.natDegree=k+1 := (truncation_top _).1
  have nz := parameter_nonzero A s hn dc ne outside (by omega) (by dsimp [n];omega)
  let φ:=Int.castRingHom ℂ
  obtain ⟨a,ha⟩:=numbered_roots (I:=I) (H.map φ) (hm.map _) (IsAlgClosed.splits _)
    (by simp [I,hm.natDegree_map])
  obtain ⟨b,hb⟩:=numbered_roots (I:=J) (G.map φ) (gm.map _) (IsAlgClosed.splits _)
    (by simp [J,gm.natDegree_map])
  have mapped : shifted n (m:ℂ)=rootPolynomial (Sum.elim a b) := by
    change H*G=shifted n (m:ℤ) at fac
    have h:=congrArg (Polynomial.map φ) fac
    rw [Polynomial.map_mul,ha,hb,←rootPolynomial_join,shifted_map] at h
    simpa [φ] using h.symm
  have tiny (i : I) : |2*(atValue A (a i)).re| * (n:ℝ) < 1 := by
    have root:=(numbered_isRoot (Sum.elim a b) (Sum.inl i))
    rw [←mapped] at root
    exact late_real_part analytic root
  have ex := partial_sum_zero A H a b ha (by omega : 0<n) hc tiny
  have vanish : obstruction A s (shifted n (m:ℤ))=0 := by
    apply (show Function.Injective φ from Int.cast_injective)
    rw [obstruction_map,map_zero,shifted_map]
    simpa only [φ,Int.coe_castRingHom,Int.cast_natCast,mapped] using ex
  have height:=parameter_root_lt_bound A s dc (by omega) nz vanish
  omega

def parameterCutoff (q : ℕ) : ℕ := Nat.log 2 (3*constantCutoff q)

theorem late_parameter {q t : ℕ} (positive : 0 < q) (odd : Odd t) (late : parameterCutoff q < t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map (Int.castRingHom ℚ)) := by
  apply irreducible_above_cutoff positive
  by_contra! small
  have relation:=JonesDegreeTests.parameter_relation odd
  have bound : 2^t ≤ 3*constantCutoff q := by omega
  exact (not_le.mpr late) (Nat.le_log_of_pow_le (by decide) bound)

theorem paper_even_degree_iff_finite {q : ℕ} (positive : 0 < q) :
    (∀ k : ℕ, 0<k →
      let t:=2*((k+2)/2)+1
      t-k ≤ 2*q → (Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map
        (Int.castRingHom ℚ)) ↔ 2*q≠t)) ↔
    (∀ k : ℕ, 0<k →
      let t:=2*((k+2)/2)+1
      t ≤ parameterCutoff q → t-k ≤ 2*q →
        (Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map
        (Int.castRingHom ℚ)) ↔ 2*q≠t)) := by
  refine ⟨fun h k hk _ =>h k hk,fun h k hk range=>?_⟩
  let t:=2*((k+2)/2)+1
  by_cases small : t ≤ parameterCutoff q
  · exact h k hk small range
  · have late:=late_parameter positive (show Odd t from ⟨_,rfl⟩) (lt_of_not_ge small)
    exact ⟨fun _=>by dsimp [t] at *;omega,fun _=>late⟩

#print axioms irreducible_above_cutoff
#print axioms paper_even_degree_iff_finite
end
end CunninghamChain.JonesEvenTrace
