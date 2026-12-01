import CunninghamJonesFactorOrders
import CunninghamJonesOrderDegrees
import CunninghamJonesCyclicDegreeSplit

/-! At a characteristic dividing the degree, a simple p-adic valuation of
P(1) puts the entire repeated residue root on one integral factor. -/
namespace CunninghamChain.CyclicJones
open Polynomial
open scoped Polynomial

theorem ramified_degree_alternative {p m j k : ℕ} [Fact p.Prime] (hj : 0<j)
    (pm : p∣m) (simple : ¬p^2∣m+j)
    (orders : ∀ q : ℕ, q.Prime → q∣j → k∣orderOf (p:ZMod q))
    {A B : ℤ[X]} (ha : A.Monic) (hb : B.Monic) (eq : A*B=jonesSumPolynomial m j)
    (zero : (B.coeff 0:ZMod p)=0) :
    k∣A.natDegree ∨ k∣B.natDegree-1 := by
  let f := Int.castRingHom (ZMod p)
  obtain ⟨b,eb⟩ := X_dvd_iff.mpr (show (B.map f).coeff 0=0 by simpa [coeff_map,f] using zero)
  have geom := jones_geometric_map f m j
  have m0 : f (m:ℤ)=0 := by simpa [f] using (ZMod.natCast_eq_zero_iff m p).mpr pm
  rw [←eq,Polynomial.map_mul,eb,m0] at geom
  have prod : (X-1)*(A.map f*b)=X^j-1 := by
    apply mul_left_cancel₀ (X_ne_zero : (X:(ZMod p)[X])≠0)
    calc
      X*((X-1)*(A.map f*b))=(X-1)*(A.map f*(X*b)) := by ring
      _ = _ := geom
      _ = X*(X^j-1) := by simp;ring
  have vals : A.eval 1*B.eval 1=(m:ℤ)+j := by
    simpa [jonesSumPolynomial,eval_finsetSum] using congrArg (fun g : ℤ[X] => g.eval 1) eq
  have no : ¬((A.map f).eval 1=0 ∧ (B.map f).eval 1=0) := by
    rintro ⟨a₁,b₁⟩
    have transfer (g : ℤ[X]) (h : (g.map f).eval 1=0) : (p:ℤ)∣g.eval 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      change f (g.eval 1)=0
      rw [←eval_map_apply]
      simpa using h
    have both := mul_dvd_mul (transfer A a₁) (transfer B b₁)
    rw [vals,←pow_two] at both
    exact simple (by exact_mod_cast both)
  by_cases a₁ : (A.map f).eval 1=0
  · right
    have b₁ : b.eval 1≠0 := by
      intro bz
      apply no ⟨a₁,?_⟩
      simp [eb,bz]
    have dv : b∣X^j-1 := prod ▸ (dvd_mul_of_dvd_right (dvd_mul_left b _) _)
    have d := factor_degree_multiple_of_orders hj orders dv b₁
    have bn : b≠0 := fun h => b₁ (by simp [h])
    have deg := congrArg natDegree eb
    rw [hb.natDegree_map,natDegree_mul X_ne_zero bn,natDegree_X] at deg
    rwa [show B.natDegree-1=b.natDegree by omega]
  · left
    have dv : A.map f∣X^j-1 := prod ▸ (dvd_mul_of_dvd_right (dvd_mul_right (A.map f) b) _)
    simpa [ha.natDegree_map] using factor_degree_multiple_of_orders hj orders dv a₁

#print axioms ramified_degree_alternative
end CunninghamChain.CyclicJones
