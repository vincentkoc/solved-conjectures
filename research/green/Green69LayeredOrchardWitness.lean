import Green69ProjectionRankReflection
import Green69LayerMidpointBucket

/-! A finite family for Green 69 with three points per line and uniformly bounded cubic sections. -/
namespace Green69LayeredOrchardWitness
open Finset Green69GridAffineCapacity Green69PlaneDegreeDimension Green69CubicEvaluationFrame
open Green69ProjectedCubicCapacity Green69GenericProjectionTests Green69ProjectionRankReflection
open Green69GridMidpointPairs Green69LayerMidpointBucket Green69LayerSphereLines

theorem pair_midpoint {a b c : Point} (h : (2:ℝ) • b=a+c) :
    pairPoint b ∈ line[ℝ,pairPoint a,pairPoint c] := by
  have eqn : AffineMap.lineMap (pairPoint a) (pairPoint c) (1/2:ℝ)=pairPoint b := by
    rw [AffineMap.lineMap_apply_module]
    apply Prod.ext
    · have H : 2*b 0=a 0+c 0 := congrFun h 0
      change (1-1/2)*a 0+1/2*c 0=b 0
      linarith
    · have H : 2*b 1=a 1+c 1 := congrFun h 1
      change (1-1/2)*a 1+1/2*c 1=b 1
      linarith
  rw [← eqn]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

theorem witness (m r : ℕ) (hm : 3 ≤ m) : ∃ A : Finset (ℝ × ℝ),
    A.card ≤ m^(r+1) ∧ Green69.AtMostOnLine 3 A ∧
    ((m^2+1)/2)^r ≤ (r*m^2+1)^3*Green69.numPairsWithThird A ∧
    ∀ S ⊆ A, Green69.OnCubic S → S.card ≤ m^8 := by
  classical
  obtain ⟨b,bestb⟩ := best m r
  obtain ⟨B,level⟩ := layer_levels b
  obtain ⟨g,inject,good⟩ := choose_projection m (r+1) {1,3}
  let f (x : Grid m (r+1)) := pairPoint (g (lift x))
  have inj : Function.Injective f := pairPoint_injective.comp inject
  let A := (layer b).image f
  have included : A ⊆ imageGrid (m:=m) g := image_subset_image (f:=f) (subset_univ _)
  refine ⟨A,(card_le_card included).trans_eq (image_size inject),?_,?_,?_⟩
  · intro S sub col
    let T := (layer b).filter fun x => f x∈S
    have eqn : T.image f=S := by
      ext p
      constructor
      · rintro hp
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hx).2
      · intro hp
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hp)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hp⟩,rfl⟩
    have original := reflects_line g (good 1 (by simp)) T (show Collinear ℝ (T.image f : Set (ℝ × ℝ)) from eqn ▸ col)
    rw [←eqn,card_image_of_injective _ inj]
    exact three_layers T B (fun x hx => level x (mem_filter.mp hx).1) original
  · let X (c : Code m r) (i : Fin 3) := stamp hm i (row c i)
    let Y (c : Code m r) (i : Fin 3) := f (X c i)
    have memA (c : Code m r) (hc : c∈codes b) (i : Fin 3) : Y c i∈A :=
      mem_image.mpr ⟨_,stamp_mem hm b hc i,rfl⟩
    have distinct (c : Code m r) {i j : Fin 3} (ij : i ≠ j) : Y c i ≠ Y c j :=
      fun eqn => stamp_distinct hm ij (inj eqn)
    have counted : (codes b).card ≤ Green69.numPairsWithThird A := by
      apply card_le_card_of_injOn (fun c : Code m r => (Y c 0,Y c 2))
      · intro c hc
        have col := pair_midpoint (a:=g (lift (X c 0))) (b:=g (lift (X c 1))) (c:=g (lift (X c 2)))
          (by simpa only [map_smul,map_add] using congrArg g (stamp_midpoint hm c))
        exact mem_filter.mpr ⟨mem_product.mpr ⟨memA c hc 0,memA c hc 2⟩,distinct c (by decide),
          Y c 1,memA c hc 1,distinct c (by decide),distinct c (by decide),col⟩
      · intro c _ d _ eqn
        apply endpoints_injective
        exact Prod.ext (stamp_injective hm 0 (inj (congrArg Prod.fst eqn)))
          (stamp_injective hm 2 (inj (congrArg Prod.snd eqn)))
    exact bestb.trans (Nat.mul_le_mul_left _ counted)
  · intro S sub cub
    obtain ⟨F,nz,deg,zero⟩ := cub
    exact sparse (by omega) g (t:=8) degree_three (good 3 (by simp)) (sub.trans included) F nz deg zero

theorem pairs_le_square (A : Finset (ℝ × ℝ)) : Green69.numPairsWithThird A ≤ A.card^2 := by
  classical
  exact (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,pow_two])

#print axioms Green69LayeredOrchardWitness.pair_midpoint
#print axioms Green69LayeredOrchardWitness.witness
#print axioms Green69LayeredOrchardWitness.pairs_le_square
end Green69LayeredOrchardWitness
