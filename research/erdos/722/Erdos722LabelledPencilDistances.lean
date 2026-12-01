import Erdos722LinearDisjointRankMetric
import Erdos722ProjectiveMetricTransport

/-! On the actual finite labels, every proper pole and starting pair in the
aligned quadratic and odd-degree designs has the two specified point spheres. -/
namespace Erdos722.PencilDistances
open CompositumPencils SublinePencils QuadraticCircleRigidity OnePoint Finset
open scoped Classical

theorem quadratic_numbers {p q h : ℕ} (hp : 1<p) (pq : p≤q) (count : h*(p-1)=(p^2-1)*(q-1)) :
    h=(p+1)*(q-1) ∧ q^2-1-h=(q-1)*(q-p) := by
  obtain ⟨s,ps⟩ := Nat.exists_eq_add_of_le hp.le
  obtain ⟨t,qt⟩ := Nat.exists_eq_add_of_le pq
  subst q
  subst p
  have sq : (1+s)^2-1=(1+s+1)*s := Nat.sub_eq_of_eq_add (by ring)
  have sub : 1+s+t-1=s+t := by omega
  have diff : 1+s+t-(1+s)=t := by omega
  have sub' : 1+s-1=s := by omega
  rw [sq,sub,sub'] at count
  have hh : h=(1+s+1)*(s+t) := Nat.eq_of_mul_eq_mul_right (m:=s) (by omega) (by rw [count];ring)
  refine ⟨by rwa [sub],?_⟩
  rw [sub,diff,hh,Nat.sub_sub]
  exact Nat.sub_eq_of_eq_add (by ring)

theorem odd_quadratic_spheres (p b n : ℕ) [hp : Fact p.Prime] (pn : 0<n) (odd : Odd b)
    (da : 2∣n) (db : b∣n) :
    ∃ D C : Finset (Finset (Fin (p^n+1))),D.IsBlockDesign 3 (p^2+1) ∧ C.IsBlockDesign 3 (p^b+1) ∧
      (compose D C).IsBlockDesign 3 (p^(2*b)+1) ∧ ∀ t f,properFrame t f →
        Nat.card {z // shell (D∪C) t f 1 z}=(p+1)*(p^b-1) ∧
        Nat.card {z // shell (D∪C) t f 2 z}=(p^b-1)*(p^b-p) := by
  let K := GaloisField p n
  let := Fintype.ofFinite K
  have k : Fintype.card K=p^n := Nat.card_eq_fintype_card.symm.trans (GaloisField.card p n pn.ne')
  have pb : 0<b := by obtain ⟨k,hk⟩ := odd;omega
  obtain ⟨E,e⟩ := scalar_at_degree p (d:=2) (by decide) da k
  obtain ⟨F,f⟩ := scalar_at_degree p pb db k
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let := Fintype.ofFinite (E⊔F : Subfield K)
  obtain ⟨j,g⟩ := lattice_orders p E F (by decide) pb da db k e f
  rw [odd.coprime_two_left.lcm_eq_mul] at j
  rw [odd.coprime_two_left.gcd_eq_one,pow_one] at g
  have jj : Nat.card (↥(E⊔F))=(p^b)^2 := by rw [j,mul_comm 2 b,pow_mul]
  have size : Nat.card (↥(E⊔F))=(Nat.card F)^2 := by rwa [f]
  have count := product_units_order E F
  rw [g,e,f] at count
  obtain ⟨h₁,h₂⟩ := quadratic_numbers hp.out.one_lt (Nat.le_self_pow pb.ne' p) count
  have num : Fintype.card (OnePoint K)=p^n+1 := by change Fintype.card (Option K)=_;rw [Fintype.card_option,k]
  let l := (Fintype.equivFinOfCardEq num).symm
  refine ⟨Sublines.blocks E.subtype l,Sublines.blocks F.subtype l,?_,?_,?_,?_⟩
  · simpa only [←Nat.card_eq_fintype_card,e] using Sublines.blocks_isBlockDesign E.subtype l
  · simpa only [←Nat.card_eq_fintype_card,f] using Sublines.blocks_isBlockDesign F.subtype l
  · simpa only [←Nat.card_eq_fintype_card,j] using compose_isBlockDesign E F l
  · intro t frame proper
    obtain ⟨a,c⟩ := quadratic_frame_spheres E F size l t frame proper
    rw [jj] at c
    exact ⟨a.trans h₁,c.trans h₂⟩

theorem five_nine_spheres (m : ℕ) (hm : 0<m) :
    ∃ D C : Finset (Finset (Fin (2^(6*m)+1))),D.IsBlockDesign 3 5 ∧ C.IsBlockDesign 3 9 ∧
      (compose D C).IsBlockDesign 3 65 ∧ ∀ t f,properFrame t f →
        Nat.card {z // shell (D∪C) t f 1 z}=21 ∧ Nat.card {z // shell (D∪C) t f 2 z}=42 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact odd_quadratic_spheres 2 3 (6*m) (Nat.mul_pos (by decide) hm) (by decide)
    (dvd_mul_of_dvd_left (by decide) m) (dvd_mul_of_dvd_left (by decide) m)

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.quadratic_numbers
#print axioms Erdos722.PencilDistances.odd_quadratic_spheres
#print axioms Erdos722.PencilDistances.five_nine_spheres
