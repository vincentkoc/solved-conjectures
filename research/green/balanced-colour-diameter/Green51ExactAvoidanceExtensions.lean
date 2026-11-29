import Green51OmittedDirectionPointCounts

/-! # Exact extension identity for subsets with missing directions -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

theorem extension_difference {C D : Finset V} {j : ℕ}
    (sub : C⊆D) (size : C.card=j) (next : D.card=j+1) : ∃ x∈D\C, D=insert x C := by
  have cnt : (D\C).card=1 := by rw [card_sdiff_of_subset sub,size,next];omega
  obtain ⟨x,hx⟩ := card_eq_one.mp cnt
  have mem : x∈D\C := by rw [hx];simp
  refine ⟨x,mem,?_⟩
  ext y
  constructor
  · intro hy
    by_cases inc : y∈C
    · exact mem_insert_of_mem inc
    · have eq := mem_sdiff.mpr ⟨hy,inc⟩
      rw [hx,mem_singleton] at eq
      exact mem_insert.mpr (Or.inl eq)
  · intro h
    rcases mem_insert.mp h with rfl|hc
    · exact (mem_sdiff.mp mem).1
    · exact sub hc

theorem exact_extensions (A T : Finset V) (nz : 0∉T) (j : ℕ) :
    ∑ C∈avoiding A T j,(safe_points A C T).card=(avoiding A T (j+1)).card*(j+1) := by
  let S := avoiding A T j
  let R := avoiding A T (j+1)
  let rel := fun (C D : Finset V) => C⊆D
  have above (C : Finset V) (hc : C∈S) :
      (R.bipartiteAbove rel C).card=(safe_points A C T).card := by
    have eq : R.bipartiteAbove rel C=(safe_points A C T).image (fun x => insert x C) := by
      ext D
      constructor
      · intro h
        obtain ⟨hd,sub⟩ := mem_filter.mp h
        obtain ⟨x,hx,ins⟩ := extension_difference sub (mem_powersetCard.mp (mem_filter.mp hc).1).2
          (mem_powersetCard.mp (mem_filter.mp hd).1).2
        obtain ⟨xD,fresh⟩ := mem_sdiff.mp hx
        refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨(mem_powersetCard.mp (mem_filter.mp hd).1).1 xD,?_⟩,ins.symm⟩
        intro block
        rcases mem_union.mp block with bad|bad
        · exact fresh bad
        · obtain ⟨z,hz,c,cc,rfl⟩ := mem_add.mp bad
          exact disjoint_left.mp (mem_filter.mp hd).2
            (mem_add.mpr ⟨z+c,xD,c,sub cc,by rw [add_assoc,ZModModule.add_self,add_zero]⟩) hz
      · rintro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨insert_avoids nz hc hx,subset_insert _ _⟩
    rw [eq]
    apply card_image_of_injOn
    intro x hx y _ eq
    change insert x C=insert y C at eq
    have xin : x∈insert y C := by rw [←eq];exact mem_insert_self _ _
    exact (mem_insert.mp xin).resolve_right (fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h))
  have below (D : Finset V) (hd : D∈R) : (S.bipartiteBelow rel D).card=j+1 := by
    have eq : S.bipartiteBelow rel D=D.powersetCard j := by
      ext C
      constructor
      · intro h
        obtain ⟨hc,sub⟩ := mem_filter.mp h
        exact mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp (mem_filter.mp hc).1).2⟩
      · intro h
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
        exact mem_filter.mpr ⟨avoid_subset hd sub sz,sub⟩
    rw [eq,card_powersetCard,(mem_powersetCard.mp (mem_filter.mp hd).1).2,Nat.choose_succ_self_right]
  calc _ = ∑ C∈S,(R.bipartiteAbove rel C).card := sum_congr rfl (fun C hc => (above C hc).symm)
       _ = ∑ D∈R,(S.bipartiteBelow rel D).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
       _ = ∑ _D∈R,(j+1) := sum_congr rfl below
       _ = _ := by simp [R]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.extension_difference
#print axioms Green51BalancedOmissions.exact_extensions
