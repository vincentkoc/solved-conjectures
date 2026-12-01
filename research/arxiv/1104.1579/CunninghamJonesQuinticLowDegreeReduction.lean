import CunninghamJonesQuinticModularCells
import CunninghamJonesQuinticSexticSpecialization

/-! The modular witnesses force the degree of every monic integral
factor to be a multiple of three. -/
namespace CunninghamChain.QuinticRunge
open Polynomial Module
noncomputable section

theorem three_dvd_factor {m : ℕ} {p : ℕ} (pp : p.Prime) (cell : Cell (m:ZMod p))
    {f : ℤ[X]} (mon : f.Monic) (dvd : f ∣ sexticP (m:ℤ)) : 3 ∣ f.natDegree := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨g,eq⟩ := dvd
  have pm := sextic_monic (m:ℤ)
  have gm := mon.of_mul_monic_left (eq ▸ pm)
  have deg := sextic_degree (m:ℤ)
  rw [eq,mon.natDegree_mul gm] at deg
  have exclude (k : ℤ[X]) (km : k.Monic) (h : k ∣ sexticP (m:ℤ)) :
      k.natDegree≠1 ∧ k.natDegree≠2 := by
    let red := Int.castRingHom (ZMod p)
    have dv := Polynomial.map_dvd red h
    rw [sextic_map] at dv
    rw [show red (m:ℤ)=(m:ZMod p) by simp [red]] at dv
    have ex := no_small_modular_factor _ cell.1 cell.2 (km.map red) dv
    rwa [km.natDegree_map] at ex
  have a := exclude f mon ⟨g,eq⟩
  have b := exclude g gm ⟨f,eq.trans (mul_comm ..)⟩
  omega

theorem three_dvd_from_cell {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    {m p : ℕ} (pp : p.Prime) (cell : Cell (m:ZMod p))
    {y : K} (hy : horner (baseValue (m:K)) y resolventData=0) : 3 ∣ finrank ℚ K := by
  have z : aeval y (sexticP (m:ℤ))=0 := (sextic_aeval ..).trans (by simpa using hy)
  have integ : IsIntegral ℤ y := ⟨_,sextic_monic _,z⟩
  have a := three_dvd_factor pp cell (minpoly.monic integ) (minpoly.isIntegrallyClosed_dvd integ z)
  have b := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R:=ℚ) y)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ integ,(minpoly.monic integ).natDegree_map] at b
  exact a.trans b

theorem three_dvd_jones_resolvent {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (t : ℕ) (odd : Odd t) (m : ℕ) (hm : m=2*((2^t+1)/3)) {y : K}
    (hy : horner (baseValue (m:K)) y resolventData=0) : 3 ∣ finrank ℚ K := by
  obtain ⟨k,hk⟩ := odd
  by_cases small : k<565
  · have h := exponent_cover ⟨k,small⟩
    change HasCell (2*((2^(2*k+1)+1)/3)) at h
    rw [←hk,←hm] at h
    obtain ⟨p,pr,ok⟩ := certified_reduction h
    exact three_dvd_from_cell pr ok hy
  · have le : 1131 ≤ t := by omega
    have power := Nat.pow_le_pow_right (by decide : 0<2) le
    have height : cutoff ≤ (m:ℤ) := by
      unfold cutoff
      rw [hm]
      exact_mod_cast (show 2^1128 ≤ 2*((2^t+1)/3) by omega)
    exact (by decide : 3∣6).trans (six_dvd_from_large_resolvent height (by simpa using hy))

#print axioms three_dvd_factor
#print axioms three_dvd_jones_resolvent
end
end CunninghamChain.QuinticRunge
