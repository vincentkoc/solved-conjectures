import Erdos722CyclicTorsionRows

/-! Any nonidentity translation preserving a prime-sized free set forces
that set into one of the disjoint full torsion fibres. -/
namespace Erdos722.CyclicPacking
open Equiv Finset
open scoped Classical
noncomputable section
variable {N : ℕ} [NeZero N]

theorem prime_periodic_mem_torsion {q : ℕ} (prime : q.Prime) (A : Finset (ZMod N))
    (size : A.card=q) {d : ZMod N} (nz : d≠0)
    (stable : A.map (turn (Equiv.refl _) d).toEmbedding=A) : A∈torsionRows q := by
  classical
  let e := Equiv.refl (ZMod N)
  have dv := order_dvd_invariant_card e d A stable
  rw [size] at dv
  have ord : addOrderOf d=q := ((Nat.dvd_prime prime).mp dv).resolve_left
    (fun h => nz (AddMonoid.addOrderOf_eq_one_iff.mp h))
  have killed : q • d=0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dv
  obtain ⟨x,hx⟩ := card_pos.mp (size.symm ▸ prime.pos)
  let a := q • x
  let R := torsionRow q a
  have fixR : R.map (turn e d).toEmbedding=R := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change q • (z+d)=a
      rw [nsmul_add,killed,add_zero]
      exact (mem_filter.mp hz).2
    · intro hy
      have h : q • y=a := (mem_filter.mp hy).2
      refine mem_map.mpr ⟨y-d,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [smul_sub,h,killed,sub_zero]
      · change y-d+d=y
        exact sub_add_cancel ..
  have st : (A∩R).map (turn e d).toEmbedding=A∩R := by rw [map_inter,stable,fixR]
  have lo := order_dvd_invariant_card e d (A∩R) st
  rw [ord] at lo
  have pos : 0<(A∩R).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  have sub : A⊆R := inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (size ▸ Nat.le_of_dvd pos lo))
  have eq : A=R := eq_of_subset_of_card_le sub ((torsion_row_card_le prime.pos a).trans_eq size.symm)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨a,mem_univ _,eq.symm⟩,size⟩

#print axioms prime_periodic_mem_torsion
end
end Erdos722.CyclicPacking
