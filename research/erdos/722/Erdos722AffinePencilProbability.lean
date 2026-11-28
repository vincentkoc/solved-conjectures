import Erdos722LatinProductRestrictions
import Erdos722AllLatinFillings
import Erdos722AffineStarBlockLayout
import Erdos722AffineTransversalGraphs
import Erdos722NonlinearLatinCubes

/-! # The probability that a point has only affine transversal graphs -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings AffineStar
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

theorem star_implies_affine {d : ℕ} (M : Matching (Cube d)) (a : AllFillings d) (o : Cube d)
    (star : HasAffineStar (cubeRule d) (fullRule d M a) o) (B : (cubeRule d).blocks) (inside : o∈B.val) :
    AffineCube (a B) := by
  let Q := cubeRule d
  obtain ⟨i,j,k,hB⟩ := block_triple Q B.prop
  have size : (insert (Q.complete i j k) {i,j,k} : Finset (Cube d)).card=4 :=
    (congrArg Finset.card hB).trans (Q.isBlockDesign.1 _ B.prop)
  have tri : ({i,j,k} : Finset (Cube d)).card=3 := by
    have h := @card_le_three (Cube d) _ i j k
    have le := card_insert_le (Q.complete i j k) ({i,j,k} : Finset (Cube d))
    omega
  obtain ⟨ij,ik,jk⟩ := card_triple_eq_three_iff.mp tri
  have on := star i j k ij ik jk (hB ▸ inside)
  have m : baseQuad Q i j k∈Q.blocks := hB ▸ B.prop
  have localClosed := (patch_closed_iff Q (fourRule Q M) (fullLaws d a) Q.isBlockDesign.1
    (fourRule_compatible Q M).project m).mp on
  have obj : (⟨_,m⟩ : Q.blocks)=B := Subtype.ext hB
  rw [obj] at localClosed
  exact (cubeLaw_closed_iff (siteOrder d B) _).mp localClosed

def pencilSize (d : ℕ) := ((2^d-1).choose 2)/3

theorem unique_point_bound {d : ℕ} (M : Matching (Cube d)) (o : Cube d) :
    64^(pencilSize d)*Nat.card {a : AllFillings d // HasAffineStar (cubeRule d) (fullRule d M a) o} ≤
      55296^(blockNumber (2^d)) := by
  let Q := cubeRule d
  let A := (univ : Finset Q.blocks).filter fun B => o∈B.val
  have card : A.card=(pencil Q o).card := by
    rw [show A=Q.blocks.attach.filter (fun B => o∈B.val) from rfl,
      filter_attach (fun B => o∈B),card_map,card_attach]
    rfl
  have pencil := pencil_card Q o
  have n : Fintype.card (Cube d)=2^d := by simp [Cube]
  rw [n] at pencil
  have exactCard : A.card=pencilSize d := by rw [card,pencilSize,← pencil];omega
  have sites : Fintype.card Q.blocks=blockNumber (2^d) := by
    rw [Fintype.card_coe,base_block_count Q.isBlockDesign,n];rfl
  have le := product_site_bound A 64 (fun _ => AffineCube)
    (fun a => HasAffineStar Q (fullRule d M a) o) (fun _ _ => by rw [affine_cube_count])
    (fun a star B hb => star_implies_affine M a o star B (mem_filter.mp hb).2)
  rwa [sites,exactCard] at le

#print axioms star_implies_affine
#print axioms pencilSize
#print axioms unique_point_bound
end
end Erdos722.PathTransport
