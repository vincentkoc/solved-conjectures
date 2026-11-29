import Green51DirectionRetraction

/-! # One missed cut for each direction -/

namespace Green51DirectionRetraction
open Finset Green53ParityThreshold Green51GirthFrame Green51NearThreshold Green51ShortRelationCode
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- The uniform list of circuit-coordinate cuts misses each given direction exactly once. -/
theorem cuts {D C : Finset G} (hC : ShortestOddCircuit D C) (hD : (relations D).card ≤ 8) :
    ∃ cut : ↥C → G →ₗ[F] F, ∀ d ∈ D, (univ.filter (fun i => cut i d = 0)).card = 1 := by
  obtain ⟨L,_,hits⟩ := fold hC hD
  have single (p : C) : ∃ l : G →ₗ[F] F, ∀ x : C, l x = if x = p then 0 else 1 := by
    obtain ⟨l,yes⟩ := extend_values (independent_erase hC p.property) (fun _ => (1:F))
    have odd := hC.2.1
    have even : Even (C.erase p.val).card := by
      rw [card_erase_of_mem p.property,Nat.even_iff]
      rw [Nat.odd_iff] at odd
      omega
    have mass : (∑ x ∈ C.erase p.val, l x) = 0 := by
      calc
        _ = ∑ _ ∈ C.erase p.val, (1:F) := sum_congr rfl (fun _ h => yes _ h)
        _ = 0 := by
          simp only [sum_const,nsmul_eq_mul,mul_one]
          exact (ZMod.natCast_eq_zero_iff _ _).2 (even_iff_two_dvd.mp even)
    have zero := congrArg l (C.sum_erase_add id p.property)
    change l ((∑ x ∈ C.erase p.val, x)+p.val) = l (∑ x ∈ C,x) at zero
    rw [map_add,map_sum,mass,zero_add,hC.2.2.1,map_zero] at zero
    refine ⟨l, fun x => ?_⟩
    by_cases eq : x = p
    · simpa [eq] using zero
    · rw [if_neg eq]
      exact yes x (mem_erase.mpr ⟨fun h => eq (Subtype.ext h),x.property⟩)
  choose l record using single
  refine ⟨fun i => (l i).comp L,fun d hd => ?_⟩
  let x : C := ⟨L d,hits d hd⟩
  have one : univ.filter (fun i : C => ((l i).comp L) d = 0) = {x} := by
    ext i
    change (i ∈ univ.filter (fun i : C => l i x = 0)) ↔ i ∈ {x}
    simp [record,eq_comm]
  rw [one,card_singleton]

/-- Every binary linear cut must miss a circuit direction. -/
theorem hit_cut {D C : Finset G} (hC : ShortestOddCircuit D C) (l : G →ₗ[F] F) :
    ∃ c ∈ C, l c = 0 := by
  by_contra! none
  have one (c : G) (hc : c ∈ C) : l c = 1 :=
    (show ∀ v : F, v = 0 ∨ v = 1 by decide) (l c) |>.resolve_left (none c hc)
  have sum := congrArg l hC.2.2.1
  simp only [map_sum,map_zero] at sum
  have h := sum_congr rfl one
  rw [h,sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at sum
  have ev := even_iff_two_dvd.mpr sum
  have od := hC.2.1
  rw [Nat.odd_iff] at od
  rw [Nat.even_iff] at ev
  omega

end Green51DirectionRetraction

#print axioms Green51DirectionRetraction.cuts
#print axioms Green51DirectionRetraction.hit_cut
