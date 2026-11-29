import Erdos722PrescribedIntersectionInterval
import Erdos722ProjectiveSublines

/-! Every prescribed bounded interval is attained, including on a concrete cofinal family of orders. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

theorem eventually_all_intersections (t J : ℕ) (ht : 0<t) :
    ∃ N : ℕ, ∀ v≥N, ∀ D T : Finset (Finset (Fin v)),
      D.IsBlockDesign t (2*t) → T.IsBlockDesign t (2*t) → ∀ j≤J,
      poissonAtom (criticalRate t) j/2≤relabellingAtom D T j ∧
        ∃ g : Perm (Fin v),common D T g=j := by
  have pos := critical_atom_positive ht J
  obtain ⟨b,hb⟩ := exists_nat_gt (2*poissonErrorConstant t/poissonAtom (criticalRate t) J)
  refine ⟨max (max (8*t) (2*t^2)) b,?_⟩
  intro v big D T d e
  obtain ⟨h,bv⟩ := max_le_iff.mp big
  apply prescribed_intersection_interval d e ht (max_le_iff.mp h).1 (max_le_iff.mp h).2
  have bound : 2*poissonErrorConstant t/poissonAtom (criticalRate t) J≤(v:ℝ) :=
    hb.le.trans (by exact_mod_cast bv)
  exact (div_le_iff₀ pos).mp bound

/-- Witt's subfield-line construction supplies the orders; both input systems remain arbitrary. -/
theorem six_point_subline_spectrum (J M : ℕ) :
    ∃ d : ℕ, 0<d ∧ M≤5^d+1 ∧
      (∃ H : Finset (Finset (Fin (5^d+1))),H.IsBlockDesign 3 6) ∧
      ∀ D T : Finset (Finset (Fin (5^d+1))), D.IsBlockDesign 3 6 → T.IsBlockDesign 3 6 →
        ∀ j≤J, poissonAtom (1/20) j/2≤relabellingAtom D T j ∧
          ∃ g : Perm (Fin (5^d+1)),common D T g=j := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨N,ready⟩ := eventually_all_intersections 3 J (by decide)
  let d := max M N + 1
  have hp := Nat.lt_pow_self (n:=d) (by decide : 1<5)
  have md : M≤d := (le_max_left M N).trans (Nat.le_succ _)
  have nd : N≤d := (le_max_right M N).trans (Nat.le_succ _)
  have pos : 0<d := by dsimp [d]; omega
  refine ⟨d,pos,by omega,?_,?_⟩
  · simpa using Sublines.exists_prime_power_subline_design 5 1 d (by decide) pos
  · have r : criticalRate 3=1/20 := by norm_num [criticalRate,Nat.choose]
    simpa only [r] using ready (5^d+1) (by omega)

#print axioms eventually_all_intersections
#print axioms six_point_subline_spectrum
end
end Erdos722.PoissonOverlap