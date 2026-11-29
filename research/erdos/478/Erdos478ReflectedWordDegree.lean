import Erdos478ReflectedRootActions
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Perfect

/-! Count conjugates by the permutations and orientations of the reflected root pairs. -/
namespace Erdos478.ReflectedOrbit
open Finset Polynomial Equiv
noncomputable section

theorem degree_le_tags {F K Y : Type*} [Field F] [Field K] [Algebra F K] [Normal F K]
    [Algebra.IsSeparable F K] [Fintype Y] (x : K) (tag : Y → K)
    (covers : ∀ g : Gal(K/F),∃ y,g x=tag y) : (minpoly F x).natDegree≤Fintype.card Y := by
  classical
  let f := (minpoly F x).map (algebraMap F K)
  have sep : f.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F x)
  have spl : f.Splits := Normal.splits inferInstance x
  have sub : f.roots.toFinset ⊆ univ.image tag := by
    intro z hz
    have root := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
    have ev : aeval z (minpoly F x)=0 := by
      change (minpoly F x).eval₂ (algebraMap F K) z=0
      rw [← eval_map]
      exact root
    obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x) ev
    obtain ⟨y,hy⟩ := covers g
    exact mem_image.mpr ⟨y,mem_univ _,hy.symm.trans hg⟩
  calc
    _ = f.natDegree := (Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective _).symm
    _ = f.roots.card := spl.natDegree_eq_card_roots
    _ = f.roots.toFinset.card := (Multiset.toFinset_card_of_nodup (nodup_roots sep)).symm
    _ ≤ _ := (card_le_card sub).trans (card_image_le.trans_eq card_univ)

theorem degree_of_reflected_sum {I F K : Type*} [Fintype I] [Field F] [Field K]
    [Algebra F K] [Normal F K] [Algebra.IsSeparable F K] (r : I → ℕ)
    (a : (i : I) → (Fin (r i) × Bool) ↪ K) (c : I → F)
    (pair : ∀ i x,a i (reflect x)=algebraMap F K (c i)-a i x)
    (closed : ∀ (g : Gal(K/F)) i x,∃ y,a i y=g (a i x)) (w : (i : I) → Fin (r i) → F) :
    (minpoly F (∑ i,∑ j,algebraMap F K (w i j)*a i (j,false))).natDegree ≤
      ∏ i,2^(r i)*(r i).factorial := by
  classical
  let T := (i : I) → PairChoice (r i)
  let tag (b : T) : K := ∑ i,∑ j,algebraMap F K (w i j)*a i ((b i).1 j,(b i).2 j)
  have cardT : Fintype.card T=∏ i,2^(r i)*(r i).factorial := by
    dsimp only [T]
    rw [Fintype.card_pi]
    simp only [choice_card]
  rw [←cardT]
  apply degree_le_tags _ tag
  intro g
  have row (i : I) := root_action_choice (a i) (algebraMap F K (c i)) (pair i)
    g.toRingHom (g.commutes (c i)) (closed g i)
  choose b hb using row
  refine ⟨b,?_⟩
  simp only [map_sum,map_mul,AlgEquiv.commutes,tag]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => congrArg (algebraMap F K (w i j)*·) (hb i j)

#print axioms degree_le_tags
#print axioms degree_of_reflected_sum
end
end Erdos478.ReflectedOrbit