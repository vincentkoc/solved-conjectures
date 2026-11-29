import Erdos478EvenGapHalfDegree
import Erdos478CoprimeRootMoments

/-! Each centered square lifts to at most two full gap roots in odd characteristic. -/
namespace Erdos478.EvenGapPolynomial
open Polynomial Finset RootMoments RootPairs SplittingDensity Filter Topology
noncomputable section

private def residues (f : ℤ[X]) (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun x => (f.map (Int.castRingHom (ZMod p))).eval x=0

private theorem count_residues (f : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    RootMoments.roots f p = ((residues f p).card : ℝ) := by
  let e : solutions f (ZMod p) ≃ (residues f p) :=
    Equiv.subtypeEquivRight fun x => by simp [residues,eval_map]
  change (Nat.card _ : ℝ)=_
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem roots_le_degree {f : ℤ[X]} (hf : f.Monic) (p : ℕ) [Fact p.Prime] :
    RootMoments.roots f p ≤ (f.natDegree:ℝ) := by
  rw [count_residues]
  let P := f.map (Int.castRingHom (ZMod p))
  have eq : residues f p = P.roots.toFinset := by
    ext x
    simp [residues,P,mem_roots (hf.map _).ne_zero,IsRoot]
  rw [eq]
  exact_mod_cast (Multiset.toFinset_card_le P.roots).trans
    ((card_roots' _).trans_eq (hf.natDegree_map _))

theorem root_lifts {p : ℕ} [Fact p.Prime] (odd : (2:ZMod p)≠0) (r : ℕ) :
    RootMoments.roots (gapPoly (2*r)) p ≤ 2*RootMoments.roots (half ℤ r) p := by
  classical
  rw [count_residues,count_residues]
  let c : ZMod p := 2*(r:ZMod p)-1
  let f (x : ZMod p) := (2*x-c)^2
  suffices h : (residues (gapPoly (2*r)) p).card ≤ 2*(residues (half ℤ r) p).card by exact_mod_cast h
  apply card_le_mul_card_image_of_maps_to (f:=f) _ 2
  · intro y _
    let S := (residues (gapPoly (2*r)) p).filter fun x => f x=y
    change S.card≤2
    by_cases empty : S.Nonempty
    · obtain ⟨a,ha⟩ := empty
      have ha' := (mem_filter.mp ha).2
      have sub : S ⊆ {a,c-a} := by
        intro x hx
        have eq : (2*x-c)^2=(2*a-c)^2 := (mem_filter.mp hx).2.trans ha'.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
        · exact mem_insert.mpr (Or.inl (mul_left_cancel₀ odd (by linear_combination e)))
        · apply mem_insert.mpr ∘ Or.inr ∘ mem_singleton.mpr
          apply mul_left_cancel₀ odd
          linear_combination e
      exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))
    · simp [not_nonempty_iff_eq_empty.mp empty]
  · intro x hx
    have root := (mem_filter.mp hx).2
    simp only [gapPoly,Polynomial.map_sub,descPochhammer_map,Polynomial.map_one,
      eval_sub,eval_one] at root
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_half]
    change (half (ZMod p) r).eval ((2*x-(2*(r:ZMod p)-1))^2)=0
    rw [transform,root,mul_zero]

theorem half_pair_mean (A : PrimeAverage) {r s : ℕ} (hr : 0<r) (hs : 0<s)
    (cop : s.Coprime r) :
    Tendsto (fun X => A.avg X (RootMoments.roots (half ℤ r) * RootMoments.roots (half ℤ s)))
      atTop (𝓝 1) := by
  apply RootMoments.joint_mean A _ _ (half_degree _ hr).monic (half_degree _ hs).monic
  · rw [map_half]; exact half_irreducible hr
  · rw [map_half]; exact half_irreducible hs
  · rwa [(half_degree _ hr).natDegree_eq,(half_degree _ hs).natDegree_eq]

#print axioms root_lifts
#print axioms half_pair_mean
end
end Erdos478.EvenGapPolynomial
