import Green51ShortenedRelations
import Green51FifteenSection
import Green51FlatSections
import Green51NineteenLabels

/-! # The optimal even code of a twenty-point extremizer in twelve dimensions -/

open Finset Green50Downsets Green50Sharp Green51TenDimensions Green51SimplexSection
open scoped Classical Pointwise
namespace Green51TwentyExtremizers
local notation "F" => ZMod 2
local notation "V" => Cube 12

/-- Full-length even binary [20,7,8] codes, with distance attained. -/
structure Optimal (C : Submodule F (Cube 20)) : Prop where
  dimension : Module.finrank F C = 7
  even : ∀ z : C, 2 ∣ (supp z.val).card
  distance : ∀ z : C, z ≠ 0 → 8 ≤ (supp z.val).card
  octad : ∃ z : C, (supp z.val).card = 8
  full : ∀ i, ∃ z : C, z.val i ≠ 0

private theorem kernel_even {n : ℕ} (a : Fin n → V) (z : (augmented a).ker) :
    2 ∣ (supp z.val).card := by
  have hz : augmented a z.val = 0 := z.property
  rw [Green51ShortenedRelations.support_sum] at hz
  have eq := congrArg Prod.fst hz
  change (∑ i ∈ supp z.val, ((1:F),a i)).1 = 0 at eq
  simpa [Prod.fst_sum,ZMod.natCast_eq_zero_iff] using eq

private theorem minimum_attained (C : Submodule F (Cube 20))
    (dim : Module.finrank F C=7) (even : ∀ x:C, 2 ∣ (supp x.val).card)
    (dist : ∀ x:C, x≠0 → 8≤(supp x.val).card) : ∃ z:C, (supp z.val).card=8 := by
  classical
  by_contra! absent
  have size : Fintype.card C=128 := by
    rw [Module.card_eq_pow_finrank (K:=F),dim,ZMod.card]
    decide
  have high (x:C) (nz:x≠0) : 20≤2*(supp x.val).card := by
    have := even x
    have := dist x nz
    have := absent x
    omega
  have bad := (Green51Hadamard.equality_words (by decide) C (by omega) high).1
  omega

/-- Every affine-three-space extremizer has a full-length [20,7,8] relation code.
The nineteen-point threshold in the hyperplane applies after deleting any site. -/
theorem present (A : Finset V) (size : A.card=20) (avoid : ¬∃ p, FlatAt A p) :
    ∃ a : Fin 20 → V, univ.image a=A ∧ Function.Injective a ∧ Optimal (augmented a).ker := by
  classical
  have free : ∀ T⊆A, T.card=4 ∨ T.card=6 → (∑ x∈T,x)≠0 :=
    fun T sub sz zero => avoid ⟨0,(flat_zero A).mpr
      ((Green51SparseDimensions.linear_three_iff A (by omega)).mpr ⟨T,sub,sz,zero⟩)⟩
  obtain ⟨a,image,inj,dist⟩ := present_labels A size free
  let P := augmented a
  have cover (s : Finset (Fin 20)) (large : 19 ≤ s.card) :
      Submodule.span F ((fun x:V => ((1:F),x)) '' (s.image a : Set V))=⊤ := by
    have sub : s.image a ⊆ A := image ▸ image_subset_image (subset_univ s)
    apply Green51FlatSections.columns_span Green51NineteenLabels.nineteen_affine (by decide)
    · rwa [card_image_of_injective _ inj]
    · exact fun ⟨p,f⟩ => avoid ⟨p,Green51FlatSections.flat_mono sub f⟩
  have col (i : Fin 20) : P (Pi.single i 1) = ((1:F),a i) := by
    simp [P,augmented,Fintype.linearCombination_apply_single]
  have top : P.range=⊤ := by
    apply top_unique
    rw [←cover univ (by decide),Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨Pi.single i 1,col i⟩
  have dims := P.finrank_range_add_finrank_ker
  rw [top,finrank_top,Module.finrank_prod,Module.finrank_self,
    show Module.finrank F (Cube 12)=12 by simp [Cube],
    show Module.finrank F (Cube 20)=20 by simp [Cube]] at dims
  have dim : Module.finrank F P.ker=7 := by omega
  refine ⟨a,image,inj,dim,kernel_even a,dist,minimum_attained P.ker dim (kernel_even a) dist,?_⟩
  intro i
  let R : Cube 20 →ₗ[F] F := LinearMap.proj i
  let L := P.domRestrict R.ker
  have surj : L.range=⊤ := by
    apply top_unique
    rw [←cover (univ.erase i) (by simp),Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    refine ⟨⟨Pi.single j 1,?_⟩,col j⟩
    change (Pi.single j (1:F) : Cube 20) i = 0
    exact Pi.single_eq_of_ne (Ne.symm (mem_erase.mp hj).1) _
  obtain ⟨v,hv⟩ := LinearMap.range_eq_top.mp surj ((1:F),a i)
  have zero : v.val i=0 := v.property
  refine ⟨⟨Pi.single i 1-v.val,?_⟩,?_⟩
  · change P (Pi.single i 1-v.val) = 0
    change P v.val = _ at hv
    rw [map_sub,col,hv,sub_self]
  · change (Pi.single i (1:F) : Cube 20) i - v.val i ≠ 0
    simp [zero]

end Green51TwentyExtremizers
#print axioms Green51TwentyExtremizers.present
