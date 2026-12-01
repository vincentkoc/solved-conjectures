import CunninghamJonesOrbitEndpointBudget
import CunninghamJonesFourOrbitCertificates
import CunninghamJonesFourthSmoothMultiplier
import CunninghamJonesFourthBinaryInitial

/-! The binary ray of the fourth Jones parameter, and a quotient obstruction
for arbitrary successors carrying a suitable common multiplier. -/
namespace CunninghamChain.CyclicJones
open Polynomial
open scoped Polynomial

theorem quotient_irreducible {j : ℕ} (div : 61440∣j+1)
    (co₁ : Nat.Coprime 11 (j+1)) (co₂ : Nat.Coprime 31 (j+1))
    {t : ZMod (j+1)} (qt : ZMod.castHom div (ZMod 61440) t=961)
    {v u : ℕ} (ht₁ : t=11^v) (ht₂ : t=31^u) : Good j := by
  have size := Nat.le_of_dvd (Nat.succ_pos j) div
  by_contra red
  have cls := (show 30∣61440 by decide).trans div
  obtain ⟨A,B,ha,hb,ab,lo,hi⟩ := fourth_split (by omega : 0<j) cls red
  obtain ⟨g,gd,g0,gj,gs,gp⟩ := JonesReflection.reflected_witness ha hb ab
  obtain ⟨c,c0,c4,cap⟩ := endpoint_budget div t qt co₁ co₂ ht₁ ht₂ g gd gs gp
  have fail := Weighted.prefix_survives (c:=c) (d:=27) g (by omega) (g0.trans lo) (gj.trans hi) gp cap
  rw [Weighted.four_closed c c0 c4] at fail
  contradiction

theorem quotient_irreducible_at {N j : ℕ} (hj : j+1=N) (div : 61440∣N)
    (co₁ : Nat.Coprime 11 N) (co₂ : Nat.Coprime 31 N)
    {t : ZMod N} (qt : ZMod.castHom div (ZMod 61440) t=961) {v u : ℕ}
    (ht₁ : t=11^v) (ht₂ : t=31^u) : Good j := by
  subst N
  exact quotient_irreducible div co₁ co₂ qt ht₁ ht₂

theorem smooth_dyadic_cutoff (a b c : ℕ) (ha : 11≤a) :
    Good (30*smoothPart a b c-1) := by
  let n := 30*smoothPart a b c
  have hn : 0<n := Nat.mul_pos (by decide) (smooth_positive ..)
  have pred : n-1+1=n := Nat.sub_add_cancel hn
  have two : 2^11∣2^a := pow_dvd_pow 2 ha
  have big : 61440∣n := by
    change 30*2^11∣30*(2^a*3^b*5^c)
    exact Nat.mul_dvd_mul_left 30 ((two.trans (dvd_mul_right ..)).trans (dvd_mul_right ..))
  have cop (p : ℕ) (h : p.Coprime 30) (a₂ : p.Coprime 2) (a₃ : p.Coprime 3) (a₅ : p.Coprime 5) :
      p.Coprime n := h.mul_right (coprime_smooth a₂ a₃ a₅ a b c)
  obtain ⟨v,vh⟩ := smooth_common_power a b c
  change Good (n-1)
  exact quotient_irreducible_at pred big (cop 11 (by decide) (by decide) (by decide) (by decide))
    (cop 31 (by decide) (by decide) (by decide) (by decide)) (t:=961) (v:=v) (u:=2)
    (by rw [map_ofNat]) vh.symm (by norm_num)

/-- All positive degrees with successor thirty times a power of two. -/
theorem binary_ray (a : ℕ) : Irreducible ((jonesSumPolynomial 342 (30*2^a-1)).map (Int.castRingHom ℚ)) := by
  by_cases small : a≤10
  · exact binary_initial small
  · simpa [smoothPart] using smooth_dyadic_cutoff a 0 0 (by omega)

#print axioms quotient_irreducible
#print axioms smooth_dyadic_cutoff
#print axioms binary_ray
end CunninghamChain.CyclicJones
