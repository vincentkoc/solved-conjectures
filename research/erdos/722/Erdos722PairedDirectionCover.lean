import Erdos722EditedBlockDirections

/-! # Covering prescribed generators by at most one incident plane per pair -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem plane_inside {U : Submodule (ZMod 2) (Cube d)} {x y : Cube d}
    (hx : x∈U) (hy : y∈U) (nx : x≠0) (ny : y≠0) (xy : x≠y) :
    ∃ B : Block d,0∈B.val ∧ x∈B.val ∧ y∈B.val ∧ ∀ z∈B.val,z∈U := by
  let Q := cubeRule d
  have three := card_triple_eq_three_iff.mpr ⟨Ne.symm nx,Ne.symm ny,xy⟩
  obtain ⟨D,⟨hD,hT⟩,_⟩ := Q.isBlockDesign.2 _ three
  let B : Block d := ⟨D,hD⟩
  have b0 : (0 : Cube d)∈B.val := hT (by simp)
  have bx : x∈B.val := hT (by simp)
  have by' : y∈B.val := hT (by simp)
  have comp := ((Q.mem_blocks B.val).mp B.prop).2 0 b0 x bx y by'
  have sub : ({0,x,y} : Finset (Cube d))⊆B.val := insert_subset b0 (insert_subset bx (singleton_subset_iff.mpr by'))
  have sz : (baseQuad Q 0 x y).card=4 := by
    rw [baseQuad,card_insert_of_notMem (Q.fresh nx.symm ny.symm xy),three]
  have eq : baseQuad Q 0 x y=B.val := eq_of_subset_of_card_le (insert_subset comp sub)
    (by rw [sz,Q.isBlockDesign.1 B.val B.prop])
  refine ⟨B,b0,bx,by',fun z h => ?_⟩
  rw [←eq] at h
  change z∈insert (0+x+y) ({0,x,y} : Finset (Cube d)) at h
  simp only [zero_add,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact U.add_mem hx hy
  · exact U.zero_mem
  · exact hx
  · exact hy

def Covers (U : Submodule (ZMod 2) (Cube d)) (T : Finset (Cube d)) (S : Finset (Block d)) :=
  (∀ B∈S,(0 : Cube d)∈B.val ∧ ∀ x∈B.val,x∈U) ∧ ∀ x∈T,∃ B∈S,x∈B.val

theorem pair_cover (U : Submodule (ZMod 2) (Cube d))
    (spare : ∀ x∈U,x≠0 → ∃ y∈U,y≠0 ∧ x≠y) (T : Finset (Cube d))
    (inside : ∀ x∈T,x∈U) (nonzero : (0 : Cube d)∉T) :
    ∃ S : Finset (Block d),Covers U T S ∧ S.card≤(T.card+1)/2 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|ht
    · exact ⟨∅,by simp [Covers],by simp⟩
    obtain ⟨x,hx⟩ := ht
    have nx : x≠0 := by rintro rfl;exact nonzero hx
    rcases (T.erase x).eq_empty_or_nonempty with e|more
    · obtain ⟨y,hy,ny,xy⟩ := spare x (inside x hx) nx
      obtain ⟨B,h0,bx,_,sub⟩ := plane_inside (inside x hx) hy nx ny xy
      have eq : T={x} := by simpa [e] using (insert_erase hx).symm
      exact ⟨{B},by simpa [Covers,eq] using And.intro (And.intro h0 sub) bx,by simp [eq]⟩
    obtain ⟨y,hy⟩ := more
    have yx := (mem_erase.mp hy).1
    have yt := (mem_erase.mp hy).2
    have ny : y≠0 := by rintro rfl;exact nonzero yt
    obtain ⟨B,h0,bx,by',sub⟩ := plane_inside (inside x hx) (inside y yt) nx ny yx.symm
    let D := (T.erase x).erase y
    have small : D ⊂ T := (erase_subset y _).trans_ssubset (erase_ssubset hx)
    obtain ⟨S,⟨legal,cover⟩,size⟩ := ih D small (fun z hz => inside z (small.subset hz))
      (fun z => nonzero (small.subset z))
    refine ⟨insert B S,⟨?_,?_⟩,?_⟩
    · simpa only [forall_mem_insert] using And.intro (And.intro h0 sub) legal
    · intro z hz
      by_cases zx : z=x
      · exact ⟨B,mem_insert_self ..,zx ▸ bx⟩
      by_cases zy : z=y
      · exact ⟨B,mem_insert_self ..,zy ▸ by'⟩
      obtain ⟨C,c,h⟩ := cover z (mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩)
      exact ⟨C,mem_insert_of_mem c,h⟩
    · have card : D.card+2=T.card := by
        have a := card_erase_add_one hx
        have b := card_erase_add_one hy
        dsimp [D]
        omega
      have ins := card_insert_le B S
      omega

#print axioms pair_cover
end
end Erdos722.SlopeEdits
