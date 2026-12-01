import Green51BinaryRankTripleOperations

/-! # four blocks realizing the three pair ranks -/

open scoped Pointwise

open Green51FibreBalance

namespace Green51TripleCubicSpectra

abbrev Space (n : ℕ) := Fin n → F

theorem rank_identity (n : ℕ) : rankOf (LinearMap.id : Space n →ₗ[F] Space n)=n := by
  exact (LinearMap.finrank_range_of_inj (f := (LinearMap.id : Space n →ₗ[F] Space n)) Function.injective_id).trans
    (by simp [Space])

theorem flat (n : ℕ) : Fits (Space n) 0 0 0 := by
  refine ⟨0,0,?_,?_,?_⟩ <;> simp [rankOf]

theorem identical (n : ℕ) : Fits (Space n) n n 0 := by
  have idrank : rankOf (LinearMap.id : Space n →ₗ[F] Space n)=n := rank_identity n
  refine ⟨LinearMap.id,LinearMap.id,idrank,idrank,?_⟩
  have eq : (LinearMap.id : Space n →ₗ[F] Space n)+LinearMap.id=0 :=
    LinearMap.ext (fun x => funext (fun i => CharTwo.add_self_eq_zero (x i)))
  simp [eq,rankOf]

theorem left_only (n : ℕ) : Fits (Space n) n 0 n := by
  exact ⟨LinearMap.id,0,rank_identity n,by simp [rankOf],by simpa only [add_zero] using rank_identity n⟩

theorem right_only (n : ℕ) : Fits (Space n) 0 n n := by
  exact ⟨0,LinearMap.id,by simp [rankOf],rank_identity n,by simpa only [zero_add] using rank_identity n⟩

theorem odd_block : Fits (F×F) 1 1 1 := by
  let i := LinearMap.inl F F F
  let f := LinearMap.fst F F F
  let g := LinearMap.snd F F F
  have fc : Function.Surjective f := fun x => ⟨(x,0),rfl⟩
  have gc : Function.Surjective g := fun x => ⟨(0,x),rfl⟩
  have fg : Function.Surjective (f+g) := fun x => ⟨(x,0),add_zero x⟩
  have one (l : F×F →ₗ[F] F) (sur : Function.Surjective l) : rankOf (i.comp l)=1 := by
    rw [rankOf,LinearMap.range_comp_of_range_eq_top i (LinearMap.range_eq_top.2 sur)]
    exact (LinearMap.finrank_range_of_inj (LinearMap.inl_injective (R := F) (M := F) (M₂ := F))).trans
      (CommSemiring.finrank_self F)
  refine ⟨i.comp f,i.comp g,one f fc,one g gc,?_⟩
  rw [←LinearMap.comp_add]
  exact one _ fg

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.rank_identity
#print axioms Green51TripleCubicSpectra.flat
#print axioms Green51TripleCubicSpectra.identical
#print axioms Green51TripleCubicSpectra.left_only
#print axioms Green51TripleCubicSpectra.right_only
#print axioms Green51TripleCubicSpectra.odd_block
