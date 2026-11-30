import Green51MarkedCellPairs
import Green51CosetFunctionSamples

/-! # Locating binary sum witnesses in complementary cosets -/

open scoped Pointwise

open Finset Green53BasisHoles Green51RectangularGraphFlats
namespace Green51UniformSliceFlatLaw
open scoped Classical Pointwise
local notation "F" => ZMod 2

theorem target_span {n k : ℕ} {U : Finset (Cube n)} (hU : U∈Green51SidonThinning.targets k univ) :
    ∃ H : Submodule F (Cube n), (∀ z∈U, z∈H) ∧ Fintype.card H ≤ 2^(k+1) := by
  classical
  obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_filter.mp hU).1
  let line := (LinearMap.id (R:=F) (M:=F)).smulRight p.1
  let M := p.2.coprod line
  refine ⟨M.range,?_,?_⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact ⟨(w,1),by simp [M,line,add_comm]⟩
  · have h := Fintype.card_le_of_surjective M.rangeRestrict (by rintro ⟨w,v,hv⟩;exact ⟨v,Subtype.ext hv⟩)
    simpa [Cube,Fintype.card_pi,pow_succ] using h

noncomputable def target_letters {n : ℕ} (H : Submodule F (Cube n)) (U : Finset (Cube n)) : Finset H :=
  univ.filter fun z => z ≠ 0 ∧ z.val∈U

theorem mapped_letters {n : ℕ} (H : Submodule F (Cube n)) (U : Finset (Cube n))
    (inside : ∀ z∈U, z∈H) :
    (target_letters H U).map ⟨Subtype.val,Subtype.val_injective⟩ = U.erase 0 := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    obtain ⟨ne,mem⟩ := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨fun h => ne (Subtype.ext h),mem⟩
  · intro hz
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    exact mem_map.mpr ⟨⟨z,inside z mem⟩,mem_filter.mpr ⟨mem_univ _,fun h => ne (congrArg Subtype.val h),mem⟩,rfl⟩

theorem target_letter_count {n : ℕ} (H : Submodule F (Cube n)) (U : Finset (Cube n))
    (inside : ∀ z∈U, z∈H) : (target_letters H U).card ≤ U.card ∧ U.card ≤ (target_letters H U).card+1 := by
  have eq := congrArg Finset.card (mapped_letters H U inside)
  rw [card_map] at eq
  rw [eq]
  exact ⟨card_le_card (erase_subset ..),by have h := pred_card_le_card_erase (s:=U) (a:=0); omega⟩

theorem pair_letter {L Y : Type*} [Fintype L] [AddCommGroup L] [DecidableEq L] [Fintype Y] [DecidableEq Y]
    {c : Y} {f : L→Y} {x y : L} (ne : x≠y) (hx : f x=c) (hy : f y=c) :
    x+y∈cell_sums c f := by
  apply mem_image.mpr
  refine ⟨{x,y},mem_powersetCard.mpr ⟨?_,by simp [ne]⟩,by simp [ne]⟩
  intro u h
  rcases mem_insert.mp h with rfl | h
  · simp [marked,hx]
  · obtain rfl := mem_singleton.mp h; simp [marked,hy]

theorem restricted_sum {n : ℕ} (K H : Submodule F (Cube n)) (e : (K×H)≃ₗ[F] Cube n)
    (embed : ∀ h : H, e (0,h)=(h:Cube n)) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (c : Y) (f : Cube n→Y) {z : H} (nz : z≠0) (hit : (z:Cube n)∈marked c f+marked c f) :
    ∃ i : K, z∈cell_sums c (restrict_cube e.toEquiv f i) := by
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
  obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective b
  have coords : (i,x)+(j,y)=(0,z) := e.injective (by rw [map_add,eq,embed])
  have hi : i+j=0 := congrArg Prod.fst coords
  have hz : x+y=z := congrArg Prod.snd coords
  have ij : i=j := by calc i=i+(j+j) := by rw [ZModModule.add_self,add_zero]
                           _=(i+j)+j := (add_assoc ..).symm
                           _=j := by rw [hi,zero_add]
  subst j
  have ne : x≠y := by rintro rfl;exact nz (hz.symm.trans (ZModModule.add_self x))
  refine ⟨i,hz ▸ pair_letter (f:=restrict_cube e.toEquiv f i) ne ?_ ?_⟩
  · exact (mem_filter.mp ha).2
  · exact (mem_filter.mp hb).2

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.target_span
#print axioms Green51UniformSliceFlatLaw.target_letters
#print axioms Green51UniformSliceFlatLaw.mapped_letters
#print axioms Green51UniformSliceFlatLaw.target_letter_count
#print axioms Green51UniformSliceFlatLaw.pair_letter
#print axioms Green51UniformSliceFlatLaw.restricted_sum
