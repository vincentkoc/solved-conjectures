import Erdos722AffinePencilProbability
import Erdos722FullLatinDesigns
import Erdos722DisjointAffineStarClasses

/-! # A star-free fully filled system is disjoint from the two marked families -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings AffineStar
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def StarFree {d : ℕ} (P : Rule (Cube d × Fibre)) := ∀ o, ¬HasAffineStar (cubeRule d) P o

/-- A point isomorphism into one of the star-free fillings cannot come from any
compatible system that has even one affine star. -/
theorem excludes_star {d : ℕ} (hd : 3≤d) (a : AllFillings d) (free : StarFree (system d hd a))
    (P : Rule (Cube d × Fibre)) (src : Compatible (cubeRule d) (pathArray d hd) P)
    (o : Cube d) (star : HasAffineStar (cubeRule d) P o) :
    classOf (labelledBlocks d P)≠classOf (design d hd a) := by
  intro eq
  change classOf (labelledBlocks d P)=classOf (labelledBlocks d (system d hd a)) at eq
  rw [class_eq_iff,labelledBlocks,labelledBlocks,relabel_iso_iff] at eq
  obtain ⟨e,iso⟩ := eq
  obtain ⟨c⟩ := fibreMap_exists src (full_compatible d (pathArray d hd) a) (path_hypotheses d hd) e iso
  exact free (c.base o) (map_affine_star c star)

theorem excludes_earlier {d : ℕ} {hd : 6≤d} (L : Layout d hd) (a : AllFillings (d+2))
    (free : StarFree (system (d+2) (by omega) a)) :
    classOf (design (d+2) (by omega) a)∉starClasses L ∧
      classOf (design (d+2) (by omega) a)∉latinClasses d hd := by
  have path : matching d hd=pathArray (d+2) (by omega) := rigidWord_matching ..
  constructor
  · intro h
    obtain ⟨v,_,eq⟩ := mem_image.mp h
    have src := star_compatible L v
    rw [path] at src
    exact excludes_star _ a free (starRule L v) src 0 (root_affine L v) eq
  · intro h
    obtain ⟨v,_,eq⟩ := mem_image.mp h
    obtain ⟨i,_,_,hi,_⟩ := coset_two_stars d hd v
    have src := latin_compatible d hd v
    rw [path] at src
    exact excludes_star _ a free (latinRule d hd v) src i hi eq

#print axioms StarFree
#print axioms excludes_star
#print axioms excludes_earlier
end
end Erdos722.PathTransport
