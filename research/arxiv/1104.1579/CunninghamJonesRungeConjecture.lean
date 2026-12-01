import CunninghamJonesRungeBound
import CunninghamJonesCofactorDegreeTest
import CunninghamJonesUniversalQuadraticTest

/-! Jones's Conjecture 4.1 in degree twice an odd prime of full binary order reduces to a finite parameter interval. -/
open Polynomial
open CunninghamChain.JonesDegreeTests
namespace CunninghamChain.JonesRunge

noncomputable def parameterBound (q : ℕ) := Nat.log 2 (3*constantBound q)

theorem late_irreducible {q t : ℕ} (prime : q.Prime) (oq : Odd q)
    (ord : orderOf (2:ZMod q)=q-1) (ot : Odd t) (ht : parameterBound q<t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map (Int.castRingHom ℚ)) := by
  have hm:=parameter_four ot.pos ot
  apply (irreducible_iff_no_block_divisor hm prime oq ord 1).mpr
  rintro ⟨A,mon,deg,dv⟩
  have cut:=quadratic_constant_bound prime.two_le (show 2 ≤ jonesConstant t by omega) mon deg dv
  have rel:=parameter_relation ot
  have pow : 2^t ≤ 3*constantBound q := by omega
  exact (not_le_of_gt ht) (Nat.le_log_of_pow_le (by decide) pow)

theorem fixed_degree_iff_finite {q : ℕ} (prime : q.Prime) (oq : Odd q)
    (ord : orderOf (2:ZMod q)=q-1) :
    (∀ t, Odd t → Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map (Int.castRingHom ℚ))) ↔
    ∀ t ≤ parameterBound q, Odd t →
      Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map (Int.castRingHom ℚ)) := by
  refine ⟨fun h t _ ot=>h t ot,fun h t ot=>?_⟩
  by_cases ht : t ≤ parameterBound q
  · exact h t ht ot
  · exact late_irreducible prime oq ord ot (lt_of_not_ge ht)

theorem paper_range_iff_finite {q : ℕ} (prime : q.Prime) (oq : Odd q)
    (ord : orderOf (2:ZMod q)=q-1) :
    (∀ k : ℕ, 0<k →
      let t:=2*((k+2)/2)+1
      t-k ≤ 2*q → (Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map
        (Int.castRingHom ℚ)) ↔ 2*q≠t)) ↔
    (∀ k : ℕ, 0<k →
      let t:=2*((k+2)/2)+1
      t ≤ parameterBound q → t-k ≤ 2*q →
        (Irreducible ((jonesSumPolynomial (jonesConstant t) (2*q)).map
        (Int.castRingHom ℚ)) ↔ 2*q≠t)) := by
  refine ⟨fun h k hk _ =>h k hk,fun h k hk range=>?_⟩
  let t:=2*((k+2)/2)+1
  by_cases small : t ≤ parameterBound q
  · exact h k hk small range
  · have late:=late_irreducible prime oq ord (show Odd t from ⟨_,rfl⟩) (lt_of_not_ge small)
    exact ⟨fun _=>by dsimp [t] at *;omega,fun _=>late⟩

#print axioms paper_range_iff_finite
end CunninghamChain.JonesRunge
