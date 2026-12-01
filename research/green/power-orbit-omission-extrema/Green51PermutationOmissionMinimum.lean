import Green51FrobeniusOmissionRigidity

/-! # the explicit extremum when the exponent permutes nonzero field elements -/

open scoped Pointwise

open Finset Green51FibreBalance Green51PowerSubspaceCovers
open scoped Classical

namespace Green51PowerOrbitOptima

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem full_section {j : ℕ} (cop : j.Coprime (Fintype.card K-1)) (U : Submodule F K) :
    (sectionSet j U).card=2^Module.finrank F U-1 := by
  classical
  have eq : sectionSet j U=(univ.filter (fun x : K => x∈U)).erase 0 := by
    ext x
    simp only [sectionSet,mem_filter,mem_erase,mem_univ,true_and]
    constructor
    · rintro ⟨ins,mem⟩
      change x∈(univ : Finset Kˣ).image (fun h : Kˣ => h.val^j) at ins
      have witness : ∃ h : Kˣ,h∈(univ : Finset Kˣ) ∧ h.val^j=x := Finset.mem_image.mp ins
      obtain ⟨h,_,hh⟩ := witness
      exact ⟨hh ▸ pow_ne_zero _ h.ne_zero,mem⟩
    · rintro ⟨nx,mem⟩
      obtain ⟨h,nh,hh⟩ := coprime_power cop x nx
      refine ⟨?_,mem⟩
      change x∈(univ : Finset Kˣ).image (fun h : Kˣ => h.val^j)
      exact Finset.mem_image.mpr ⟨Units.mk0 h nh,mem_univ _,hh⟩
  rw [eq,card_erase_of_mem (by simp)]
  have sub : (univ.filter (fun x : K => x∈U)).card=Fintype.card U := by
    exact (Fintype.card_subtype _).symm
  rw [sub,Module.card_eq_pow_finrank (K := F),ZMod.card]

theorem least_full {m : ℕ} (dim : Module.finrank F K=m) {j : ℕ}
    (cop : j.Coprime (Fintype.card K-1)) (k : ℕ) : bestSection K j k=2^(m-k)-1 := by
  obtain ⟨U,cap,hu⟩ := Nat.find_spec (candidate_sections K j k)
  change (sectionSet j U).card=bestSection K j k at hu
  have rank := Submodule.finrank_quotient_add_finrank U
  rw [dim] at rank
  have lower : m-k ≤ Module.finrank F U := by omega
  apply le_antisymm
  · obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := K)
      (show m-k ≤ Module.finrank F K by omega)
    let V := Submodule.span F (Set.range v)
    have rv : Module.finrank F V=m-k := by simpa [V] using finrank_span_eq_card hv
    have rankV := Submodule.finrank_quotient_add_finrank V
    rw [dim,rv] at rankV
    apply Nat.find_min' (candidate_sections K j k)
    exact ⟨V,by omega,by rw [full_section cop,rv]⟩
  · rw [←hu,full_section cop]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) lower) 1

theorem permutation_minimum [DecidableEq K] {m : ℕ} (dim : Module.finrank F K=m) (hm : 2 ≤ m) (odd : Odd m)
    (k e : ℕ) (cop : (2^(e+m)-3).Coprime (2^m-1)) :
    IsLeast (counts K k e) ((2^(m-k)-1)*2^(m-1)) := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  simpa only [least_full dim (show (2^(e+m)-3).Coprime (Fintype.card K-1) by rwa [card]),cop.gcd_eq_one,mul_one] using original_minimum dim hm odd k e

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.full_section
#print axioms Green51PowerOrbitOptima.least_full
#print axioms Green51PowerOrbitOptima.permutation_minimum
