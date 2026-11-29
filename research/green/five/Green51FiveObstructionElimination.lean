import Green51FiveColumnBasis
import Green51FiveCoordinateWeights

/-! # Lifting a zero-sum cover to two linear functionals -/

namespace Green51FiveColumns
open Finset Green53ParityThreshold Green51DirectionColumns Green51BooleanTable Green51CriticalColours
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

theorem transfer_cover (E:Finset G)
    (L:Module.Dual F (matrix (fun d:E => (d:G))).ker ≃ₗ[F] V)
    (ci:Function.Injective (col (fun d:E => (d:G)))) (A B:Finset V)
    (cover:A∪B=univ.image (fun d:E => L (col (fun d:E => (d:G)) d)))
    (az:(∑ x∈A,x)=0) (bz:(∑ x∈B,x)=0) : Colourable E := by
  classical
  let v (i:E) : G := i
  let w (i:E) := L (col v i)
  let S := univ.image w
  have inj : Function.Injective w := L.injective.comp ci
  have liftSet (T:Finset V) (sub:T⊆S) (z:(∑ x∈T,x)=0) :
      ∃ l:G →ₗ[F] F,∀ i:E,l (v i)=if w i∈T then 1 else 0 := by
    let U := univ.filter (fun i => w i∈T)
    have im : U.image w=T := by
      ext x
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hx)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have total : (∑ i∈U,col v i)=0 := by
      apply L.injective
      rw [map_sum,map_zero]
      change (∑ i∈U,w i)=0
      rw [←im,sum_image (fun _ _ _ _ e => inj e)] at z
      exact z
    obtain ⟨l,h⟩ := cut v U total
    exact ⟨l,fun i => by simpa [U] using h i⟩
  change A∪B=S at cover
  obtain ⟨l,hl⟩ := liftSet A (cover ▸ subset_union_left) az
  obtain ⟨m,hm⟩ := liftSet B (cover ▸ subset_union_right) bz
  refine ⟨l.prod m,fun d hd zero => ?_⟩
  let i:E := ⟨d,hd⟩
  have mem : w i∈A∪B := cover.symm ▸ mem_image.mpr ⟨_,mem_univ _,rfl⟩
  rcases mem_union.mp mem with a|b
  · have h := congrArg Prod.fst zero
    change l (v i)=0 at h
    simp [hl i,a] at h
  · have h := congrArg Prod.snd zero
    change m (v i)=0 at h
    simp [hm i,b] at h

theorem no_five {E:Finset G} (zero:0∉E) (crit:Critical E)
    (dim:Module.finrank F (matrix (fun d:E => (d:G))).ker=5) : False := by
  classical
  let v (i:E) : G := i
  have nz (i:E) : v i≠0 := fun h => zero (h ▸ i.property)
  obtain ⟨ci,tri⟩ := Green51SmallColumns.geometry (col v) (no_short crit)
  obtain ⟨L,anchors⟩ := basis_labels v dim
  let w (i:E) := L (col v i)
  let S := univ.image w
  have units (i:Fin 5) : unit i∈S := by
    obtain ⟨j,hj⟩ := anchors i
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  have free : ∀ x∈S,∀ y∈S,x+y∉S := by
    intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,_,eq⟩ := mem_image.mp h
    apply tri i j k
    exact L.injective ((L.map_add _ _).trans eq.symm)
  have no0 : 0∉S := fun h => free 0 h 0 h (by simpa using h)
  have rows := chart_rows v Subtype.val_injective nz L ci anchors
  obtain ⟨A,B,cover,az,bz⟩ := zero_sum_cover S units no0 free rows
  exact crit.1 (transfer_cover E L ci A B cover az bz)
end Green51FiveColumns

#print axioms Green51FiveColumns.transfer_cover
#print axioms Green51FiveColumns.no_five
