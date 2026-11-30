import CunninghamJonesMonicResultants

/-! A common residue factor forces a quadratic loss in the derivative resultant. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset
open scoped Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]

theorem cluster_power_dvd {ι : Type*} [DecidableEq ι] {x : R} {H : R[X]} (nz : H≠0)
    (s : Finset ι) (F : ι→R[X]) (mon : ∀ i∈s,(F i).Monic) (div : (∏ i∈s,F i)∣H)
    (cross : ∀ i∈s, ∀ k∈s, i≠k → x∣(F i).resultant (F k)) :
    x^((s.card-1)*s.card)∣H.resultant H.derivative := by
  obtain ⟨Q,fac⟩ := div
  let G := ∏ i∈s,F i
  change H=G*Q at fac
  have gm : G.Monic := monic_prod_of_monic _ _ mon
  have qnz : Q≠0 := by intro z;rw [z,mul_zero] at fac;exact nz fac
  have row {i} (mem : i∈s) : x^(s.card-1) ∣ (F i).resultant H.derivative := by
    have pay : (∏ _k∈s.erase i,x) ∣ ∏ k∈s.erase i,(F i).resultant (F k) :=
      prod_dvd_prod_of_dvd _ _ fun k hk => cross i mem k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm
    rw [prod_const,card_erase_of_mem mem] at pay
    rw [fac]
    exact pay.trans (cross_row_dvd F s mem (mon i mem) Q)
  have all : (∏ _i∈s,x^(s.card-1)) ∣ ∏ i∈s,(F i).resultant H.derivative :=
    prod_dvd_prod_of_dvd _ _ fun _ mem => row mem
  rw [prod_const,←pow_mul] at all
  have prod : G.resultant H.derivative=∏ i∈s,(F i).resultant H.derivative := by
    apply resultant_prod_left
    · exact prod_ne_zero_iff.mpr fun i hi => ((mon i hi).leadingCoeff.trans_ne one_ne_zero)
    · rfl
  rw [←prod] at all
  have factor (V : R[X]) : G.resultant V ∣ H.resultant V := by
    rw [fac]
    rw [natDegree_mul gm.ne_zero qnz,resultant_mul_left _ _ _ _ le_rfl]
    exact dvd_mul_right ..
  exact all.trans (factor _)

#print axioms cluster_power_dvd
end CunninghamChain.JonesFactorCounting
