import CunninghamJonesOrderConnectivity
import CunninghamJonesConsecutiveConstants

/-! For a product of consecutive constants the totient condition fixes
the only possible split. A single edge across it excludes reducibility. -/
namespace CunninghamChain
open Polynomial
open scoped Polynomial

theorem jones_link_excludes_identity {j p s q : ℕ} (link : JonesOrderLink j p s)
    (qp : q.Prime) (one : (s:ZMod q)=1) : ¬q∣j := by
  rintro qj
  obtain ⟨_,_,k,miss,ord⟩ := link
  have small := (ord q qp qj).2
  rw [one,orderOf_one] at small
  exact miss (Nat.dvd_one.mp small ▸ one_dvd j)

theorem jones_consecutive_order_link {u j p s : ℕ} (hu : 1<u) (hj : 0<j)
    (hc : j.Coprime (u*(u+1)).totient) (pp : p.Prime) (pu : p∣u) (sp : s.Prime) (su : s∣u+1)
    (link : JonesOrderLink j p s) :
    Irreducible ((jonesSumPolynomial (u*(u+1)) j).map (Int.castRingHom ℚ)) := by
  by_contra red
  obtain ⟨v,_,eq,_,_,A,B,ha,hab,ca,cb⟩ := JonesRoughDegrees.consecutive_split_of_reducible
    (by nlinarith : 3≤u*(u+1)) hj hc red
  have mono : StrictMono (fun n : ℕ => n*(n+1)) := strictMono_nat_of_lt_succ (by intro n;nlinarith)
  have same := mono.injective eq
  subst v
  have lc := congrArg leadingCoeff hab
  rw [leadingCoeff_mul,ha.leadingCoeff,one_mul,((jonesSumPolynomial_shape _ _).2 hj).leadingCoeff] at lc
  exact jones_no_link_across_factors hj ha lc hab pp sp (by simpa only [ca,Int.natAbs_natCast] using pu)
    (by simpa only [cb,Int.natAbs_natCast] using su) link

/-- At the fourth Jones parameter, the link itself rules out both
prime divisors of the totient. The order graph may be disconnected. -/
theorem jones_fourth_crossing_link {j p : ℕ} (hj : 0<j) (pp : p.Prime) (pd : p∣18)
    (link : JonesOrderLink j p 19) :
    Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ)) := by
  have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (jones_link_excludes_identity link Nat.prime_two (by decide))).symm
  have c3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (jones_link_excludes_identity link Nat.prime_three (by decide))).symm
  have hc : j.Coprime (2^2*3^3) := Nat.coprime_mul_iff_right.mpr ⟨c2.pow_right 2,c3.pow_right 3⟩
  apply jones_consecutive_order_link (u:=18) (by decide) hj _ pp pd (by decide : Nat.Prime 19) (dvd_refl _) link
  simpa only [show (18*(18+1)).totient=2^2*3^3 by decide] using hc

#print axioms jones_link_excludes_identity
#print axioms jones_consecutive_order_link
#print axioms jones_fourth_crossing_link
end CunninghamChain
