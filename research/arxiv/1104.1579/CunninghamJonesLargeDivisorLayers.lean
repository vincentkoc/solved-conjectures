import CunninghamJonesPrimeLayerBudget
import Mathlib.Data.Nat.Totient

/-! A large prime divisor of an odd degree controls all cyclotomic layers involving it. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial
noncomputable section

theorem odd_layer_count {d : ℕ} (odd : Odd d) :
    binaryCount (cyclotomic d (ZMod 2))=d.totient/orderOf (2:ZMod d) := by
  have cop := odd.coprime_two_left
  let : NeZero (d:ZMod 2) :=
    ⟨fun h => Nat.prime_two.coprime_iff_not_dvd.mp cop ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩
  have nd := (squarefree_iff_nodup_normalizedFactors (cyclotomic_ne_zero d (ZMod 2))).mp
    (squarefree_cyclotomic d (ZMod 2))
  have count := normalizedFactors_cyclotomic_card (p:=2) (f:=1) (K:=ZMod 2) (by decide) cop
  rw [Multiset.toFinset_card_of_nodup nd,←orderOf_units,ZMod.coe_unitOfCoprime] at count
  simpa only [binaryCount,pow_one,Nat.cast_ofNat] using count

theorem order_le_divisor_layers {q d : ℕ} (qd : q∣d) (odd : Odd d) :
    binaryCount (cyclotomic d (ZMod 2))*orderOf (2:ZMod q)≤d.totient := by
  have proj := orderOf_map_dvd (ZMod.castHom qd (ZMod q)).toMonoidHom (2:ZMod d)
  have divides : orderOf (2:ZMod q)∣orderOf (2:ZMod d) := by
    have h : (ZMod.castHom qd (ZMod q)).toMonoidHom (2:ZMod d)=(2:ZMod q) :=
      map_ofNat (ZMod.castHom qd (ZMod q)) 2
    simpa only [h] using proj
  have positive : 0<orderOf (2:ZMod d) := by
    have u := orderOf_pos (ZMod.unitOfCoprime 2 odd.coprime_two_left)
    rwa [←orderOf_units,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] at u
  rw [odd_layer_count odd]
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd positive divides)).trans (Nat.div_mul_le_self ..)

theorem large_divisor_factor_count {m q : ℕ} (hp : q.Prime) (odd : Odd (m*q)) :
    (localFactors (m*q)).card≤1+m+(m*q)/orderOf (2:ZMod q) := by
  let j := m*q
  let r := orderOf (2:ZMod q)
  let f := fun d : ℕ => binaryCount (cyclotomic d (ZMod 2))
  have jp : 0<j := odd.pos
  have mp : 0 < m := by
    by_contra! z
    have zm : m=0 := by omega
    exact (Nat.ne_of_gt jp) (by simp [j,zm])
  have qo : Odd q := odd.of_dvd_nat (dvd_mul_left q m)
  have rp : 0<r := by
    have u := orderOf_pos (ZMod.unitOfCoprime 2 qo.coprime_two_left)
    simpa [r,←orderOf_units,ZMod.coe_unitOfCoprime] using u
  let S := j.divisors.filter (q∣·)
  let T := j.divisors.filter (fun d => ¬q∣d)
  have total : (∑ d∈S,f d*r)≤j := by
    calc _ ≤ ∑ d∈S,d.totient := sum_le_sum (fun d hd => by
                obtain ⟨dv,inc⟩ := mem_filter.mp hd
                exact order_le_divisor_layers inc (odd.of_dvd_nat (Nat.dvd_of_mem_divisors dv)))
         _ ≤ ∑ d∈j.divisors,d.totient := sum_le_sum_of_subset (filter_subset _ _)
         _ = _ := Nat.sum_totient _
  have major : ∑ d∈S,f d≤j/r := by
    apply (Nat.le_div_iff_mul_le rp).mpr
    simpa only [Finset.sum_mul] using total
  have inc : T⊆m.divisors := by
    intro d hd
    obtain ⟨mem,no⟩ := mem_filter.mp hd
    have c := (hp.coprime_iff_not_dvd.mpr no).symm
    exact Nat.mem_divisors.mpr ⟨c.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors mem),mp.ne'⟩
  have minor : ∑ d∈T,f d ≤ m := by
    calc _ ≤ ∑ d∈T,d.totient := sum_le_sum (fun d hd => by
                unfold f
                rw [odd_layer_count (odd.of_dvd_nat (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))]
                exact Nat.div_le_self ..)
         _ ≤ ∑ d∈m.divisors,d.totient := sum_le_sum_of_subset inc
         _ = _ := Nat.sum_totient _
  have split : (∑ d∈S,f d)+(∑ d∈T,f d)=∑ d∈j.divisors,f d := sum_filter_add_sum_filter_not _ _ _
  have nz : (X^j-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero jp (1:ZMod 2)
  have x : binaryCount X=1 := by simp [binaryCount,normalizedFactors_irreducible irreducible_X]
  have b := binary_factor_bound jp
  rw [binaryCount_mul X_ne_zero nz,x,←prod_cyclotomic_eq_X_pow_sub_one jp (ZMod 2),
    binaryCount_prod _ _ (fun d _ => cyclotomic_ne_zero d (ZMod 2))] at b
  change (localFactors j).card≤1+∑ d∈j.divisors,f d at b
  change (localFactors j).card≤1+m+j/r
  omega

#print axioms large_divisor_factor_count
end
end CunninghamChain.JonesFactorCounting
