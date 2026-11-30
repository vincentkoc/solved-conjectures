import MinModulusDoublingHole
import MinModulusSaturatedQuotientBasis
/-! A complete exterior basis over an order-three fiber has at most two elements in a cyclic quotient. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [IsAddCyclic K]

theorem saturation_small {A : Finset (G N)} (v : IsValidMod A) (ha : 0∈A)
    {d : G N} (da : d∈A) (order : addOrderOf d=3) (φ : G N →+ K)
    (hd : φ d=0) (three : kernelSize φ=3) (full : Fintype.card K=2^(exterior A {d}).card) :
    Fintype.card K ≤ 4 := by
  classical
  let E := exterior A {d}
  have dn : d≠0 := by rintro rfl;simp at order
  have sub : ({d} : Finset (G N))⊆A.erase 0 := singleton_subset_iff.mpr (mem_erase.mpr ⟨dn,da⟩)
  have dense : kernelSize φ<2*2^({d} : Finset (G N)).card := by simp [three]
  have basis := saturated_basis v ha sub φ (by simpa using hd) dense full
  have all (y : K) : represented A d φ y := by
    obtain ⟨t,eq⟩ := basis.2 y
    exact ⟨t.val,mem_powerset.mp t.property,eq⟩
  have c3 : Nat.Coprime 3 (Fintype.card K) := by rw [full];exact (by decide : Nat.Coprime 3 2).pow_right _
  have killed (x : G N) (hx : x∈E) : 4 • φ x=0 := by
    by_contra nz
    have h3 : 3 • φ x≠0 := by
      intro dead
      have ord := Nat.eq_one_of_dvd_coprimes c3 (addOrderOf_dvd_iff_nsmul_eq_zero.mpr dead) addOrderOf_dvd_card
      have zero : φ x=0 := (AddMonoid.addOrderOf_eq_one_iff.mp ord)
      exact nz (by rw [zero,nsmul_zero])
    have xa : x∈A := mem_of_mem_erase (mem_sdiff.mp hx).1
    exact scalar_hole v ha da xa order φ hd three h3 nz ⟨all _,all _⟩
  have everything (y : K) : 4 • y=0 := by
    obtain ⟨t,ht,eq⟩ := all y
    rw [←eq,subsetSum,map_sum,Finset.smul_sum]
    exact sum_eq_zero (fun x hx => killed x (ht hx))
  have b := IsAddCyclic.card_nsmul_eq_zero_le (α:=K) (n:=4) (by decide)
  simpa [everything] using b

#print axioms Arxiv.«2607.08366».SubgroupPacking.saturation_small
end Arxiv.«2607.08366».SubgroupPacking
