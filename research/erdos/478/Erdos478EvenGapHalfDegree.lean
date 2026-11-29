import Erdos478CenteredEvenGapPolynomial
import Erdos478GapSplittingTest
import Mathlib.FieldTheory.Minpoly.Field

/-! The squared centered root has exactly half the degree of the factorial-gap root. -/
namespace Erdos478.EvenGapPolynomial
open Polynomial SplittingDensity
noncomputable section

abbrev fullGap (r : ℕ) := (gapPoly (2*r)).map (Int.castRingHom ℚ)

theorem fullGap_degree {r : ℕ} (hr : 0<r) : (fullGap r).IsMonicOfDegree (2*r) := by
  have h := gap_degree (show 0<2*r by omega)
  exact ⟨(h.monic.natDegree_map _).trans h.natDegree_eq,h.monic.map _⟩

theorem fullGap_irreducible {r : ℕ} (hr : 0<r) : Irreducible (fullGap r) := by
  simpa only [fullGap,gapPoly,Polynomial.map_sub,descPochhammer_map,Polynomial.map_one] using
    GapFamilies.irreducible_gap_rat (show 0<2*r by omega)

def centered {F : Type*} [Field F] (r : ℕ) (x : F) : F := 2*x-(2*(r:F)-1)

theorem half_aeval {K : Type*} [Field K] [Algebra ℚ K] {r : ℕ} {x : K}
    (hx : aeval x (fullGap r)=0) : aeval ((centered r x)^2) (half ℚ r)=0 := by
  rw [← eval_map_algebraMap] at hx ⊢
  simp only [fullGap,gapPoly,Polynomial.map_sub,descPochhammer_map,Polynomial.map_one,
    eval_sub,eval_one] at hx
  rw [map_half,centered,transform,hx,mul_zero]

theorem half_minpoly {K : Type*} [Field K] [Algebra ℚ K] {r : ℕ} (hr : 0<r) {x : K}
    (hx : aeval x (fullGap r)=0) : minpoly ℚ ((centered r x)^2)=half ℚ r := by
  let y := (centered r x)^2
  let P := minpoly ℚ y
  let Q : ℚ[X] := (C 2*X-C (2*(r:ℚ)-1))^2
  have Qdeg : Q.natDegree=2 := by
    dsimp [Q]
    rw [natDegree_pow,natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · rw [natDegree_C]; simp
  have hy : aeval y (half ℚ r)=0 := half_aeval hx
  have iy : IsIntegral ℚ y := ⟨_,(half_degree ℚ hr).monic,hy⟩
  have ev : aeval x Q=y := by simp [Q,y,centered,aeval_def]
  have van : aeval x (P.comp Q)=0 := by rw [aeval_comp,ev];exact minpoly.aeval ℚ y
  have deg : (P.comp Q).natDegree=P.natDegree*2 := by rw [natDegree_comp,Qdeg]
  have pos : 0<P.natDegree := minpoly.natDegree_pos iy
  have nz : P.comp Q≠0 := by intro h;rw [h,natDegree_zero] at deg;omega
  have le := natDegree_le_of_dvd (minpoly.dvd ℚ x van) nz
  have id := minpoly.eq_of_irreducible_of_monic (fullGap_irreducible hr) hx (fullGap_degree hr).monic
  rw [←id,(fullGap_degree hr).natDegree_eq,deg] at le
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic iy) (half_degree ℚ hr).monic
    (minpoly.dvd ℚ y hy)
  rw [(half_degree ℚ hr).natDegree_eq]
  change r≤P.natDegree
  omega

attribute [-instance] DivisionRing.toRatAlgebra in
theorem half_irreducible {r : ℕ} (hr : 0<r) : Irreducible (half ℚ r) := by
  let : Fact (Irreducible (fullGap r)) := ⟨fullGap_irreducible hr⟩
  let x := AdjoinRoot.root (fullGap r)
  have hx : aeval x (fullGap r)=0 := by
    dsimp [x]
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  have hy := half_aeval hx
  have iy : IsIntegral ℚ ((centered r x)^2) := ⟨_,(half_degree ℚ hr).monic,hy⟩
  exact (half_minpoly hr hx) ▸ minpoly.irreducible iy

#print axioms half_minpoly
#print axioms half_irreducible
end
end Erdos478.EvenGapPolynomial
