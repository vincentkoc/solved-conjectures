import Erdos722PairedDirectionCover

/-! # A small plane cover of an arbitrary binary direction space of rank at least two -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem generators (U : Submodule (ZMod 2) (Cube d)) :
    ∃ T : Finset (Cube d),T.card=Module.finrank (ZMod 2) U ∧ (0 : Cube d)∉T ∧
      Submodule.span (ZMod 2) (T : Set (Cube d))=U := by
  let b := Module.finBasis (ZMod 2) U
  let f := U.subtype ∘ b
  refine ⟨univ.image f,?_,?_,?_⟩
  · have inj : Function.Injective f := fun _ _ h => b.injective (Subtype.ext h)
    rw [card_image_of_injective _ inj]
    simp
  · rintro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact b.ne_zero i (Subtype.ext e)
  · have eq : (↑(univ.image f) : Set (Cube d))=U.subtype '' Set.range b := by
      ext x
      simp [f,Function.comp_def]
    rw [eq,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]

theorem basis_plane_cover (U : Submodule (ZMod 2) (Cube d)) (rank : 2≤Module.finrank (ZMod 2) U) :
    ∃ T : Finset (Cube d),∃ S : Finset (Block d),Submodule.span (ZMod 2) (T : Set (Cube d))=U ∧
      Covers U T S ∧ S.card≤(Module.finrank (ZMod 2) U+1)/2 := by
  obtain ⟨T,card,nz,span⟩ := generators U
  have inside (x) (hx : x∈T) : x∈U := span ▸ Submodule.subset_span hx
  have spare (x : Cube d) (_ : x∈U) (_ : x≠0) : ∃ y∈U,y≠0 ∧ x≠y := by
    have n : 1<T.card := by omega
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp n
    by_cases eq : x=a
    · exact ⟨b,inside b hb,fun h => nz (h ▸ hb),eq ▸ ab⟩
    · exact ⟨a,inside a ha,fun h => nz (h ▸ ha),eq⟩
  obtain ⟨S,ok,lim⟩ := pair_cover U spare T inside nz
  exact ⟨T,S,span,ok,card ▸ lim⟩

private theorem power_room {n : ℕ} (hn : 3≤n) : 2*n+1<2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ];omega

theorem exterior_budget (S : Finset (Block d)) (origin : ∀ B∈S,(0 : Cube d)∈B.val)
    (hd : 3≤d) (cap : S.card≤(d+1)/2) : ∃ o : Cube d,∀ B∈S,o∉B.val := by
  let A := S.biUnion fun B => B.val.erase 0
  have cut : A.card≤3*S.card := by
    have count (B : Block d) (h : B∈S) : (B.val.erase 0).card=3 := by
      rw [card_erase_of_mem (origin B h), (cubeRule d).isBlockDesign.1 _ B.prop]
    apply card_biUnion_le.trans
    rw [sum_congr rfl count,sum_const,nsmul_eq_mul,Nat.mul_comm]
    exact le_rfl
  have big := power_room hd
  have small : (insert (0 : Cube d) A).card<(univ : Finset (Cube d)).card := by
    have ins := card_insert_le (0 : Cube d) A
    rw [card_univ,show Fintype.card (Cube d)=2^d by simp [Cube]]
    omega
  obtain ⟨o,_,h⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  refine ⟨o,fun B hb mem => h ?_⟩
  by_cases z : o=0
  · simp [z]
  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨B,hb,mem_erase.mpr ⟨z,mem⟩⟩)

#print axioms basis_plane_cover
#print axioms exterior_budget
end
end Erdos722.SlopeEdits
