import Green51RepeatedAffineCodes
import Green51FifteenSection
import Green51AffineRankTest

/-! # The rank of the augmented columns and affine equivalence of sixteen-point relations -/

open Finset Green50Downsets Green50Sharp Green51TenDimensions Green51PairedTypes Green51SimplexSection
open scoped Classical Pointwise
namespace Green51SixteenOrbits
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem augmented_rank {n : ℕ} (o : Fin n) (a : Fin n → G) :
    Module.finrank F (augmented a).range = 1 + Module.finrank F (directions (univ.image a)) := by
  classical
  let A := univ.image a
  let L := directions A
  let P := augmented a
  let fst := LinearMap.fst F F L
  let snd := LinearMap.snd F F L
  let J : F × L →ₗ[F] F × G := fst.prod (L.subtype.comp snd + fst.smulRight (a o))
  have site (i) : a i ∈ A := mem_image_of_mem a (mem_univ i)
  have col (i : Fin n) : ((1 : F),a i) ∈ P.range := by
    refine ⟨Pi.single i 1, ?_⟩
    simp only [P,augmented,Fintype.linearCombination_apply_single,one_smul]
  have forward : P.range ≤ J.range := by
    rintro _ ⟨z,rfl⟩
    change (∑ i, z i • ((1:F),a i)) ∈ J.range
    apply Submodule.sum_mem
    intro i _
    apply J.range.smul_mem
    have diff : a i + a o ∈ L := Submodule.subset_span (add_mem_add (site i) (site o))
    refine ⟨(1, ⟨_,diff⟩), ?_⟩
    change ((1 : F),a i + a o + (1 : F) • a o) = (1,a i)
    rw [one_smul,add_assoc,ZModModule.add_self,add_zero]
  have sub : L ≤ P.range.comap (LinearMap.inr F F G) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    change ((0 : F),a i+a j) ∈ P.range
    simpa only [Prod.mk_add_mk, show (1:F)+1=0 by decide] using P.range.add_mem (col i) (col j)
  have back : J.range ≤ P.range := by
    rintro _ ⟨⟨t,w⟩,rfl⟩
    have sw : ((0:F),w.val) ∈ P.range := sub w.property
    have sum := P.range.add_mem sw (P.range.smul_mem t (col o))
    simpa [J,fst,snd,Prod.smul_mk,smul_eq_mul] using sum
  have inj : Function.Injective J := by
    rintro ⟨t,x⟩ ⟨u,y⟩ eq
    have first : t = u := congrArg Prod.fst eq
    subst u
    have second : x.val + t • a o = y.val + t • a o := congrArg Prod.snd eq
    exact Prod.ext rfl (Subtype.ext (add_right_cancel second))
  rw [show (augmented a).range=J.range from le_antisymm forward back,J.finrank_range_of_inj inj,
    Module.finrank_prod,Module.finrank_self]

omit [Fintype G] in
private theorem present (A : Finset G) (size : A.card = 16)
    (sum : (∑ x ∈ A, x) = 0) (avoid : ¬FlatAt A 0) :
    ∃ a : Fin 16 → G, univ.image a = A ∧
      (fun _ => 1) ∈ (augmented a).ker ∧
      ∀ x : (augmented a).ker, x ≠ 0 → 16 ≤ 2 * (supp x.val).card := by
  classical
  have free : ∀ T ⊆ A, T.card = 4 ∨ T.card = 6 → (∑ x ∈ T, x) ≠ 0 :=
    fun T sub sz zero => avoid ((flat_zero A).mpr
      ((Green51SparseDimensions.linear_three_iff A (by omega)).mpr ⟨T,sub,sz,zero⟩))
  obtain ⟨a,image,inj,dist⟩ := present_labels A size free
  refine ⟨a,image,?_,fun z nz => by have := dist z nz; omega⟩
  change augmented a (fun _ => (1:F)) = 0
  have total : ∑ i, a i = 0 := by
    rw [←image,Finset.sum_image inj.injOn] at sum
    exact sum
  apply Prod.ext
  · simp [augmented,Fintype.linearCombination_apply,Prod.fst_sum]
    decide
  · simpa [augmented,Fintype.linearCombination_apply,Prod.snd_sum] using total

/-- With sixteen labels of zero sum and no linear three-space in the double,
equality of affine ranks is sufficient for affine equivalence. -/
theorem of_equal_rank (A B : Finset G) (ac : A.card = 16) (bc : B.card = 16)
    (az : (∑ x ∈ A, x) = 0) (bz : (∑ x ∈ B, x) = 0)
    (af : ¬FlatAt A 0) (bf : ¬FlatAt B 0)
    (ranks : Module.finrank F (directions A) = Module.finrank F (directions B)) :
    ∃ (g : G ≃ₗ[F] G) (t : G), A.image (fun x => g x + t) = B := by
  classical
  obtain ⟨a,ha,ao,ad⟩ := present A ac az af
  obtain ⟨b,hb,bo,bd⟩ := present B bc bz bf
  have ar := augmented_rank 0 a
  have br := augmented_rank 0 b
  rw [ha] at ar
  rw [hb] at br
  have ak := (augmented a).finrank_range_add_finrank_ker
  have bk := (augmented b).finrank_range_add_finrank_ker
  have equal : Module.finrank F (augmented a).ker = Module.finrank F (augmented b).ker := by omega
  obtain ⟨σ,hs⟩ := Green51RepeatedAffineCodes.permutation 0 (augmented a).ker (augmented b).ker ao bo ad bd equal
  have ker : (augmented a).ker = (augmented (fun i => b (σ.symm i))).ker := by
    ext z
    change augmented a z = 0 ↔ augmented (fun i => b (σ.symm i)) z = 0
    rw [augmented_reindex]
    exact hs z
  obtain ⟨g,t,map⟩ := affine_of_relations 0 a _ ker
  refine ⟨g,t,?_⟩
  rw [←ha,←hb,image_image]
  ext x
  simp only [mem_image,mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ.symm i,(map i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨σ i,by simpa using map (σ i)⟩

theorem rank_bounds (A : Finset G) (ac : A.card = 16)
    (az : (∑ x ∈ A, x) = 0) (af : ¬FlatAt A 0) :
    10 ≤ Module.finrank F (directions A) ∧ Module.finrank F (directions A) ≤ 14 := by
  obtain ⟨a,ha,ao,ad⟩ := present A ac az af
  let C := (augmented a).ker
  have divisor := Green51RepeatedAffineCodes.pattern_divisor 0 C ao ad
  have bound := Nat.le_of_dvd (by decide : 0 < 16) divisor
  have cap : Module.finrank F C ≤ 5 := by
    by_contra! high
    have pw := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 5 ≤ Module.finrank F C - 1 by omega)
    norm_num at pw
    omega
  have pos : 0 < Module.finrank F C := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨_,ao⟩,?_⟩
    intro zero
    exact one_ne_zero (congrArg (fun z:C => z.val (0:Fin 16)) zero)
  have rank := augmented_rank 0 a
  rw [ha] at rank
  have dims := (augmented a).finrank_range_add_finrank_ker
  change _ + Module.finrank F C = Module.finrank F (Cube 16) at dims
  rw [show Module.finrank F (Cube 16) = 16 by simp [Cube]] at dims
  omega

end Green51SixteenOrbits
#print axioms Green51SixteenOrbits.augmented_rank
#print axioms Green51SixteenOrbits.of_equal_rank
#print axioms Green51SixteenOrbits.rank_bounds
