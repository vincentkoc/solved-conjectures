import Green51DirectionRetraction

/-! # Two-coordinate kernels in actual binary sumsets -/

namespace Green51DirectionRetraction
open Finset Green53ParityThreshold Green51GirthFrame Green51NearThreshold Green51ShortRelationCode
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module F G] [Module.Finite F G] [DecidableEq G]

/-- Avoiding the origin and having at most three excess directions suffices for one
codimension-two kernel to avoid the entire direction set. -/
theorem two_coordinates (D : Finset G) (zero : 0 ∉ D)
    (rank : D.card ≤ Module.finrank F (Submodule.span F (D:Set G)) + 3) :
    ∃ L : G →ₗ[F] F × F, ∀ d ∈ D, L d ≠ 0 := by
  rcases choose_circuit D with ⟨l,ones⟩ | ⟨C,m⟩
  · refine ⟨l.prod 0, fun d hd h => ?_⟩
    have bad := congrArg Prod.fst h
    change l d = 0 at bad
    rw [ones d hd] at bad
    exact one_ne_zero bad
  have odd := m.2.1
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < C.card by rw [Nat.odd_iff] at odd; omega)
  have sum := C.sum_erase_add id hp
  change (∑ x ∈ C.erase p, x) + p = ∑ x ∈ C, x at sum
  rw [m.2.2.1] at sum
  have rest : (∑ x ∈ C.erase p, x) = p := (eq_neg_of_add_eq_zero_left sum).trans
    (neg_eq_of_add_eq_zero_left (ZModModule.add_self _))
  have nonempty : (C.erase p).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at rest
    exact zero (rest ▸ m.1 hp)
  obtain ⟨l,good,last⟩ := frame_projection _ nonempty (independent_erase m hp)
  obtain ⟨f,_,into⟩ := fold m (at_most_eight D rank)
  refine ⟨l.comp f,fun d hd => ?_⟩
  change l (f d) ≠ 0
  by_cases eq : f d = p
  · rwa [eq,←rest]
  · exact good _ (mem_erase.mpr ⟨eq,into d hd⟩)

/-- Green 51 for an arbitrary nonempty set whose missing directions have at most
three more elements than their binary rank. -/
theorem missing_kernel [Fintype G] (A : Finset G) (nonempty : A.Nonempty)
    (rank : (A+A)ᶜ.card ≤ Module.finrank F (Submodule.span F (↑((A+A)ᶜ : Finset G) : Set G)) + 3) :
    ∃ L : G →ₗ[F] F × F, (L.ker : Set G) ⊆ (↑(A+A) : Set G) := by
  obtain ⟨a,ha⟩ := nonempty
  have inside : (0:G) ∈ A+A := ZModModule.add_self a ▸ add_mem_add ha ha
  obtain ⟨L,miss⟩ := two_coordinates (A+A)ᶜ (by simpa using inside) rank
  refine ⟨L,fun x hx => ?_⟩
  by_contra out
  exact miss x (mem_compl.mpr out) (LinearMap.mem_ker.mp hx)

end Green51DirectionRetraction

namespace Green51DirectionRetraction
open Finset Green53ParityThreshold
open scoped Classical Pointwise
/-- The largest affine coset in the actual doubled set has codimension at most two
under the size-versus-rank condition on its missing directions. -/
theorem original {n : ℕ} (A : Finset (Fin n → F)) (nonempty : A.Nonempty)
    (rank : (A+A)ᶜ.card ≤ Module.finrank F (Submodule.span F (↑((A+A)ᶜ : Finset _) : Set (Fin n → F))) + 3) :
    n ≤ maxCosetDim F (Fin n → F) ↑(A+A) + 2 := by
  obtain ⟨f,inside⟩ := missing_kernel A nonempty rank
  have dim := f.finrank_range_add_finrank_ker
  have r := Submodule.finrank_le f.range
  simp only [Module.finrank_prod,Module.finrank_self] at r
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  have lower : Module.finrank F f.ker ≤ maxCosetDim F (Fin n → F) ↑(A+A) := by
    apply le_csSup
    · refine ⟨n,?_⟩
      rintro _ ⟨S,_,rfl⟩
      simpa using Submodule.finrank_le S.direction
    · exact ⟨f.ker.toAffineSubspace,inside,by rw [Submodule.toAffineSubspace_direction]⟩
  omega

end Green51DirectionRetraction

#print axioms Green51DirectionRetraction.two_coordinates
#print axioms Green51DirectionRetraction.missing_kernel
#print axioms Green51DirectionRetraction.original
