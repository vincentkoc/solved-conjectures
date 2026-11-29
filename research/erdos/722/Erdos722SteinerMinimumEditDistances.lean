import Erdos722MaximalEditShells
import Erdos722SteinerExactPlaneSpectrum

/-! # Exact minimum table edit distances for the attainable index-four point groups -/
namespace Erdos722.EditRadius
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions RigidityDistance PlaneSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem maximal_edit_distances (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    let n := 2^d
    (design d hd a).IsBlockDesign 3 4 ∧ ball hd a 0=∅ ∧ ball hd a 2=reached hd a ∧
    (ball hd a 2 \ ball hd a 1).card=3*(n-1)*(n-2) ∧
    2*(ball hd a 1).card+12*n=5*n^3+9*n^2 := by
  obtain ⟨g,_,pres⟩ := maximal_group_gauge hd a maximal
  obtain ⟨u,rfl⟩ := filling_from_gauge (pathArray d hd) a g fun t => (pres t).mpr
  let a := cosets g u
  let n := 2^d
  obtain ⟨ball2,diff⟩ := gauge_shells hd g u
  have count : (ball hd a 2 \ ball hd a 1).card=3*(n-1)*(n-2) := by
    rw [show ball hd a 2 \ ball hd a 1=badFamily g from diff,bad_family_count hd g u]
  have inside : ball hd a 1⊆ball hd a 2 := by
    intro K h
    obtain ⟨p,b,le,eq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨p,b,le.trans (by decide),eq⟩
  have add := card_sdiff_of_subset inside
  have le := card_le_card inside
  obtain ⟨host,_,total⟩ := maximal_exact_spectrum hd a maximal
  refine ⟨host,ball_zero ..,ball2,count,?_⟩
  change 2*(ball hd a 1).card+12*n=5*n^3+9*n^2
  change 2*(reached hd a).card+30*n=5*n^3+15*n^2+12 at total
  rw [←show ball hd a 2=reached hd a from ball2] at total
  have n2 : 2≤n := (by decide : 2≤2^3).trans (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le n2
  have combined : (ball hd a 1).card+3*(n-1)*(n-2)=(ball hd a 2).card := by omega
  rw [show n-1=k+1 by omega,show n-2=k by omega] at combined
  rw [hk] at total ⊢
  nlinarith only [total,combined]

theorem first_orders :
    (∀ a : AllFillings 3,Nat.card (automorphisms (design 3 (by decide) a))=256 →
      (ball (by decide) a 1).card=1520 ∧ (ball (by decide) a 2 \ ball (by decide) a 1).card=126) ∧
    (∀ a : AllFillings 4,Nat.card (automorphisms (design 4 (by decide) a))=1024 →
      (ball (by decide) a 1).card=11296 ∧ (ball (by decide) a 2 \ ball (by decide) a 1).card=630) := by
  constructor <;> intro a h <;> obtain ⟨_,_,_,x,y⟩ := maximal_edit_distances (by decide) a h <;> norm_num at x y <;> omega

#print axioms maximal_edit_distances
#print axioms first_orders
end
end Erdos722.EditRadius
