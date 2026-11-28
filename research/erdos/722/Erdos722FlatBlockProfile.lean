import Erdos722FlatIntersectionMoments

/-! # Explicit numbers of quadruples meeting an affine flat in zero, one, two or four points -/
namespace Erdos722.BinaryFlats
open Finset FourPoint
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def fourInside (m : ℕ) := m.choose 3/4
def twoInside (n m : ℕ) := m.choose 2*(n-2)/2-6*fourInside m
def oneInside (n m : ℕ) := m*(n-1).choose 2/3-2*twoInside n m-4*fourInside m
def noneInside (n m : ℕ) := n.choose 3/4-oneInside n m-twoInside n m-fourInside m

/-- For a closed point set, the four possible intersection numbers depend only
on the numbers of points of the base and of the flat. -/
theorem intersection_numbers {d : ℕ} {C : Finset (Cube d)} (law : Closed C) :
    let f := meets (cubeRule d).blocks C
    let n := 2^d
    let m := C.card
    f 4=fourInside m ∧ f 3=0 ∧ f 2=twoInside n m ∧ f 1=oneInside n m ∧ f 0=noneInside n m := by
  let n := 2^d
  let m := C.card
  let H := (cubeRule d).blocks
  let f := meets H C
  have size : Fintype.card (Cube d)=n := by simp [Cube,n]
  have flag (k : ℕ) (hk : k≤3) :
      (4-k).choose (3-k)*(∑ j∈range 5, f j*j.choose k)=m.choose k*(n-k).choose (3-k) := by
    rw [←grouped_moment (cubeRule d).isBlockDesign C k,←size]
    exact flag_moment (cubeRule d).isBlockDesign C hk
  have z : f 3=0 := no_three law
  have h0 := flag 0 (by decide)
  have h1 := flag 1 (by decide)
  have h2 := flag 2 (by decide)
  have h3 := flag 3 (by decide)
  norm_num [sum_range_succ,z,Nat.choose] at h0 h1 h2 h3
  change f 4=fourInside m ∧ f 3=0 ∧ f 2=twoInside n m ∧ f 1=oneInside n m ∧ f 0=noneInside n m
  have a4 : f 4=fourInside m := by dsimp [fourInside];omega
  have a2 : f 2=twoInside n m := by dsimp [twoInside];rw [←a4];omega
  have a1 : f 1=oneInside n m := by dsimp [oneInside];rw [←a4,←a2];omega
  have a0 : f 0=noneInside n m := by dsimp [noneInside];rw [←a1,←a2,←a4];omega
  exact ⟨a4,z,a2,a1,a0⟩

#print axioms fourInside
#print axioms twoInside
#print axioms oneInside
#print axioms noneInside
#print axioms intersection_numbers
end
end Erdos722.BinaryFlats
