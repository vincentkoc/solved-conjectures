import CunninghamJonesSemiprimeDegreeResidues
import CunninghamJonesFourthCyclicWitness
import CunninghamJonesRamifiedRepunit

/-! Ramified and unramified complementary degree certificates for 1,919 and 3,839. -/
namespace CunninghamChain.CyclicJones
open Polynomial
open scoped Polynomial
set_option maxRecDepth 20000
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem verify_order {n m p : ℕ} (np : 0<n) (period : (p:ZMod m)^n=1)
    (short : ∀ q : Fin (n+1), q.val.Prime → q.val∣n → (p:ZMod m)^(n/q.val)≠1) :
    orderOf (p:ZMod m)=n := by
  apply orderOf_eq_of_pow_and_pow_div_prime np period
  intro q qp qn
  exact short ⟨q,by have := Nat.le_of_dvd np qn;omega⟩ qp qn

private theorem extend_order {p b j k : ℕ} (bj : b∣j) (h : k∣orderOf (p:ZMod b)) :
    k∣orderOf (p:ZMod j) := by
  have e := orderOf_map_dvd (ZMod.castHom bj (ZMod b)).toMonoidHom (p:ZMod j)
  exact h.trans (by simpa using e)

private theorem phase_1919_2 {F : (ZMod 2)[X]} (dv : F∣∑ i ∈ Finset.range 1919, (X:(ZMod 2)[X])^i) :
    F.natDegree%25=0 ∨ F.natDegree%25=18 := by
  have small : orderOf (2:ZMod 19)=18 := verify_order (by decide) (by decide) (by decide +kernel)
  have large : orderOf (2:ZMod 101)=100 := verify_order (by decide) (by decide) (by decide +kernel)
  have d : 25∣orderOf (2:ZMod 101) := by rw [large];decide
  have r := semiprime_residues (a:=19) (b:=101) (j:=1919) (k:=25)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (small.trans (by decide)) d
    (extend_order (by decide : 101∣1919) d) dv
  exact r

private theorem phase_3839_2 {F : (ZMod 2)[X]} (dv : F∣∑ i ∈ Finset.range 3839, (X:(ZMod 2)[X])^i) :
    F.natDegree%87=0 ∨ F.natDegree%87=10 := by
  have small : orderOf (2:ZMod 11)=10 := verify_order (by decide) (by decide) (by decide +kernel)
  have large : orderOf (2:ZMod 349)=348 := verify_order (by decide) (by decide) (by decide +kernel)
  have d : 87∣orderOf (2:ZMod 349) := by rw [large];decide
  have r := semiprime_residues (a:=11) (b:=349) (j:=3839) (k:=87)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (small.trans (by decide)) d
    (extend_order (by decide : 349∣3839) d) dv
  exact r

private theorem phase_3839_19 {F : (ZMod 19)[X]} (dv : F∣∑ i ∈ Finset.range 3839, (X:(ZMod 19)[X])^i) :
    F.natDegree%87=0 ∨ F.natDegree%87=10 := by
  have small : orderOf (19:ZMod 11)=10 := verify_order (by decide) (by decide) (by decide +kernel)
  have large : orderOf (19:ZMod 349)=87 := verify_order (by decide) (by decide) (by decide +kernel)
  have d : 87∣orderOf (19:ZMod 349) := by rw [large]
  have r := semiprime_residues (a:=11) (b:=349) (j:=3839) (k:=87)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (small.trans (by decide)) d
    (extend_order (by decide : 349∣3839) d) dv
  exact r

theorem degree_3839 : Irreducible ((jonesSumPolynomial 342 3839).map (Int.castRingHom ℚ)) := by
  by_contra red
  obtain ⟨A,B,ha,hb,ab,a0,b0⟩ := fourth_split (by decide : 0<3839) (by decide) red
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have ar := phase_3839_19 (complement_dvd_repunit (by decide : 19∣342) ab (by rw [b0];decide))
  have br := phase_3839_2 (complement_dvd_repunit (by decide : 2∣342) ((mul_comm ..).trans ab) (by rw [a0];decide))
  rw [ha.natDegree_map] at ar
  rw [hb.natDegree_map] at br
  have deg : A.natDegree+B.natDegree=3839 := by rw [←ha.natDegree_mul hb,ab,(jonesSumPolynomial_shape 342 3839).1]
  omega

theorem degree_1919 : Irreducible ((jonesSumPolynomial 342 1919).map (Int.castRingHom ℚ)) := by
  by_contra red
  obtain ⟨A,B,ha,hb,ab,a0,b0⟩ := fourth_split (by decide : 0<1919) (by decide) red
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have alt := ramified_degree_alternative (k:=25) (by decide : 0<1919) (by decide : 19∣342)
    (by decide) (fun q qp qj => ?_) ha hb ab (by rw [b0];decide)
  · have br := phase_1919_2 (complement_dvd_repunit (by decide : 2∣342) ((mul_comm ..).trans ab) (by rw [a0];decide))
    rw [hb.natDegree_map] at br
    have ne : B.natDegree≠0 := by
      intro z
      have one := hb.natDegree_eq_zero.mp z
      simp [one] at b0
    have deg : A.natDegree+B.natDegree=1919 := by rw [←ha.natDegree_mul hb,ab,(jonesSumPolynomial_shape 342 1919).1]
    omega
  · rw [show 1919=19*101 by decide,qp.dvd_mul] at qj
    rcases qj with l|r
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 19)).mp l
      rw [show ((19:ℕ):ZMod 19)=0 by decide,orderOf_zero]
      exact dvd_zero _
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 101)).mp r
      have e : orderOf (19:ZMod 101)=25 := verify_order (by decide) (by decide) (by decide +kernel)
      simpa only [Nat.cast_ofNat,e] using (dvd_refl 25)

#print axioms degree_1919
#print axioms degree_3839
end CunninghamChain.CyclicJones
