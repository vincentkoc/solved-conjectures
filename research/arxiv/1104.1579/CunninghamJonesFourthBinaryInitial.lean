import CunninghamJonesBinaryResidueTables
import CunninghamJonesConsecutiveOrderLink
import CunninghamJonesFourthInitialRays

/-! Short initial degrees on the binary ray of successors. -/
namespace CunninghamChain.CyclicJones
set_option maxRecDepth 24000
set_option exponentiation.threshold 12000

private theorem binary_59 : Good 59 := by
  apply jones_fourth_crossing_link (p:=2) (by decide) (by decide) (by decide)
  refine ⟨by decide,by decide,29,by decide,?_⟩
  intro q qp qj
  have sel : q=59 := by
    simpa only [Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 59)] using qj
  rcases sel with rfl
  · exact ⟨order_prime_factor _ (e:=2) (by decide : Nat.Prime 29) (by decide) (by decide),
      order_prime_factor _ (e:=1) (by decide : Nat.Prime 29) (by decide) (by decide)⟩

private theorem binary_119 : Good 119 := by
  apply jones_fourth_crossing_link (p:=3) (by decide) (by decide) (by decide)
  refine ⟨by decide,by decide,2,by decide,?_⟩
  intro q qp qj
  have sel : q=7 ∨ q=17 := by
    rw [show 119=7*(17) by decide,qp.dvd_mul] at qj
    simpa only [Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 7),Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 17)] using qj
  rcases sel with rfl|rfl
  · exact ⟨order_prime_factor _ (e:=3) (by decide : Nat.Prime 2) (by decide) (by decide),
      order_prime_factor _ (e:=3) (by decide : Nat.Prime 2) (by decide) (by decide)⟩
  · exact ⟨order_prime_factor _ (e:=8) (by decide : Nat.Prime 2) (by decide) (by decide),
      order_prime_factor _ (e:=4) (by decide : Nat.Prime 2) (by decide) (by decide)⟩

private theorem binary_959 : Good 959 := by
  apply jones_fourth_crossing_link (p:=3) (by decide) (by decide) (by decide)
  refine ⟨by decide,by decide,2,by decide,?_⟩
  intro q qp qj
  have sel : q=7 ∨ q=137 := by
    rw [show 959=7*(137) by decide,qp.dvd_mul] at qj
    simpa only [Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 7),Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 137)] using qj
  rcases sel with rfl|rfl
  · exact ⟨order_prime_factor _ (e:=3) (by decide : Nat.Prime 2) (by decide) (by decide),
      order_prime_factor _ (e:=3) (by decide : Nat.Prime 2) (by decide) (by decide)⟩
  · exact ⟨order_prime_factor _ (e:=68) (by decide : Nat.Prime 2) (by decide) (by decide),
      order_prime_factor _ (e:=34) (by decide : Nat.Prime 2) (by decide) (by decide)⟩

private theorem binary_7679 : Good 7679 := by
  apply jones_fourth_crossing_link (p:=3) (by decide) (by decide) (by decide)
  refine ⟨by decide,by decide,2,by decide,?_⟩
  intro q qp qj
  have sel : q=7 ∨ q=1097 := by
    rw [show 7679=7*(1097) by decide,qp.dvd_mul] at qj
    simpa only [Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 7),Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 1097)] using qj
  rcases sel with rfl|rfl
  · exact ⟨order_prime_factor _ (e:=3) (by decide : Nat.Prime 2) (by decide) (by decide),
      order_prime_factor _ (e:=3) (by decide : Nat.Prime 2) (by decide) (by decide)⟩
  · exact ⟨order_prime_factor _ (e:=548) (by decide : Nat.Prime 2) (by decide) (by decide),
      order_prime_factor _ (e:=548) (by decide : Nat.Prime 2) (by decide) (by decide)⟩

private theorem binary_30719 : Good 30719 := by
  apply jones_fourth_crossing_link (p:=2) (by decide) (by decide) (by decide)
  refine ⟨by decide,by decide,2,by decide,?_⟩
  intro q qp qj
  have sel : q=13 ∨ q=17 ∨ q=139 := by
    rw [show 30719=13*(17*(139)) by decide,qp.dvd_mul,qp.dvd_mul] at qj
    simpa only [Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 13),Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 17),Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 139)] using qj
  rcases sel with rfl|rfl|rfl
  · exact ⟨order_prime_factor _ (e:=6) (by decide : Nat.Prime 2) (by decide) (by decide),
      order_prime_factor _ (e:=6) (by decide : Nat.Prime 2) (by decide) (by decide)⟩
  · exact ⟨order_prime_factor _ (e:=4) (by decide : Nat.Prime 2) (by decide) (by decide),
      order_prime_factor _ (e:=4) (by decide : Nat.Prime 2) (by decide) (by decide)⟩
  · exact ⟨order_prime_factor _ (e:=69) (by decide : Nat.Prime 2) (by decide) (by decide),
      order_prime_factor _ (e:=69) (by decide : Nat.Prime 2) (by decide) (by decide)⟩

theorem binary_initial {a : ℕ} (ha : a≤10) : Good (30*2^a-1) := by
  interval_cases a
  · exact jones_nine_frobenius_degree (j:=29) (h:=14) (by decide) (by decide)
  · exact binary_59
  · exact binary_119
  · exact jones_nine_frobenius_degree (j:=239) (h:=119) (by decide) (by decide)
  · exact jones_nine_frobenius_degree (j:=479) (h:=239) (by decide) (by decide)
  · exact binary_959
  · exact degree_1919
  · exact degree_3839
  · exact binary_7679
  · exact jones_nine_frobenius_degree (j:=15359) (h:=7679) (by decide) (by decide)
  · exact binary_30719

#print axioms binary_initial
end CunninghamChain.CyclicJones
