import HosoyaTowerWeightedQuotients
import HosoyaFifthTowerObservable

/-! Relative cyclotomic weights at the successive powers of five. -/
namespace Arxiv.«2211.10788».FifthTowerJoint
open Finset FifthTower Erdos478.FrobeniusCounts QuinticTests
noncomputable section
open scoped Classical
variable {e : ℕ} {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (L : Layer K e)

omit [IsGalois ℚ K] in
private theorem lower : L.cyclo≤L.first.cyclo := by
  intro g h
  change g (L.z^(5^e))=L.z^(5^e)
  rw [map_pow,show g L.z=L.z from h]

omit [IsGalois ℚ K] in
private theorem normal_cyclo : L.cyclo.Normal := by
  constructor
  intro h hh g
  have pow : ((g⁻¹) L.z)^modulus e=1 := by rw [←map_pow,L.primitive.pow_eq_one,map_one]
  obtain ⟨i,_,hi⟩ := L.primitive.eq_pow_of_pow_eq_one pow
  have fix : h ((g⁻¹) L.z)=(g⁻¹) L.z := by rw [←hi,map_pow,show h L.z=L.z from hh]
  change g (h ((g⁻¹) L.z))=L.z
  rw [fix]
  exact g.apply_symm_apply _

private theorem first_index : L.first.cyclo.index=4 := by
  let M : Layer K 0 :=
    { z := L.first.z
      primitive := L.first.primitive
      lift := L.first.lift
      power := fun b => by simpa [modulus] using L.first.fifth b }
  exact M.index_cyclo.trans (by decide)

theorem relative_cyclo_sum (W : Aut K → ℝ) {d : ℕ} (coprime : Nat.Coprime 5 d)
    (inv : ∀ h g : Aut K, W (h^d*g)=W g) :
    (5^e:ℝ)*(∑ h : L.cyclo,W h.val)=∑ g : L.first.cyclo,W g.val := by
  let H := L.cyclo.subgroupOf L.first.cyclo
  let : L.cyclo.Normal := normal_cyclo L
  have rank : H.index=5^e := by
    have eq := Subgroup.relIndex_mul_index (lower L)
    rw [first_index,L.index_cyclo,Nat.totient_prime_pow_succ Nat.prime_five] at eq
    change H.index*4=5^e*(5-1) at eq
    omega
  have cop : H.index.Coprime d := by rw [rank]; exact coprime.pow_left _
  have law := weighted_subgroup H (fun g => W g.val) cop (fun h g => inv h.val g.val)
  rw [rank,Nat.cast_pow,Nat.cast_ofNat] at law
  have changeSum : (∑ h : H,W h.val.val)=∑ g : L.cyclo,W g.val :=
    (Subgroup.subgroupOfEquivOfLe (lower L)).toEquiv.sum_comp (fun g => W g.val)
  rwa [changeSum] at law

#print axioms relative_cyclo_sum
end
end Arxiv.«2211.10788».FifthTowerJoint
