import Mathlib

/-! A finite-field polynomial's counts over extensions determine its monic factor counts. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

def degreeCount {p : ℕ} [Fact p.Prime] (F : (ZMod p)[X]) (k : ℕ) : ℕ :=
  ((normalizedFactors F).toFinset.filter fun g => g.natDegree=k).card

theorem extension_count_divisor_sum {p : ℕ} [Fact p.Prime] {F : (ZMod p)[X]} (nz : F≠0)
    {n : ℕ} (hn : n≠0) :
    Nat.card {x : AlgebraicClosure (ZMod p) // F.aeval x=0 ∧ x^(p^n)=x} =
      ∑ k ∈ n.divisors, k*degreeCount F k := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let B := (normalizedFactors F).toFinset
  let A := B.filter (fun g => g.natDegree∣n)
  have good {g : (ZMod p)[X]} : g∈A ↔ (Irreducible g ∧ g.Monic ∧ g∣F) ∧ g.natDegree∣n := by
    simp only [A,B,Finset.mem_filter,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff nz]
  have fixed {g : (ZMod p)[X]} (hg : Irreducible g) {x : K} (hx : g.aeval x=0) :
      g.natDegree∣n ↔ x^(p^n)=x := by
    rw [hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,←hg.dvd_iff_aeval_eq_zero hx]
    simp [Nat.card_eq_fintype_card,sub_eq_zero]
  let S := {x : K // F.aeval x=0 ∧ x^(p^n)=x}
  let T := (g : ↥A) × (g.val.rootSet K)
  let fromRoot : S → T := fun x =>
    let g := minpoly (ZMod p) x.val
    have hi := Algebra.IsIntegral.isIntegral (R:=ZMod p) x.val
    have hg : Irreducible g := minpoly.irreducible hi
    have hx : g.aeval x.val=0 := minpoly.aeval _ _
    ⟨⟨g,good.mpr ⟨⟨hg,minpoly.monic hi,(hg.dvd_iff_aeval_eq_zero hx).mp x.property.1⟩,
      (fixed hg hx).mpr x.property.2⟩⟩,x.val,mem_rootSet.mpr ⟨hg.ne_zero,hx⟩⟩
  let toRoot : T → S := fun ⟨g,x⟩ =>
    let hg := good.mp g.property
    let hx := (mem_rootSet.mp x.property).2
    ⟨x.val,(hg.1.1.dvd_iff_aeval_eq_zero hx).mpr hg.1.2.2,(fixed hg.1.1 hx).mp hg.2⟩
  let E : S ≃ T :=
    { toFun := fromRoot
      invFun := toRoot
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨g,x⟩
        have hg := good.mp g.property
        have hm := minpoly.eq_of_irreducible_of_monic hg.1.1 (mem_rootSet.mp x.property).2 hg.1.2.1
        apply Sigma.ext (Subtype.ext hm.symm)
        exact (Subtype.heq_iff_coe_eq (fun y => Iff.of_eq (congrArg (fun f : (ZMod p)[X] => y∈f.rootSet K) hm.symm))).mpr rfl }
  calc
    Nat.card S = ∑ g : ↥A, Fintype.card (g.val.rootSet K) := by
      rw [Nat.card_congr E,Nat.card_eq_fintype_card]; exact Fintype.card_sigma
    _ = ∑ g ∈ A, g.natDegree := by
      calc _ = ∑ g : ↥A, g.val.natDegree := by
              apply Finset.sum_congr rfl
              intro g _
              exact card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible (good.mp g.property).1.1)
                (IsAlgClosed.splits _)
           _ = _ := Finset.sum_attach A _
    _ = ∑ k ∈ n.divisors, k*degreeCount F k := by
      have mass := Finset.sum_fiberwise_eq_sum_filter' B n.divisors Polynomial.natDegree id
      simpa [A,B,degreeCount,Nat.mem_divisors,hn,Nat.mul_comm] using mass.symm

#print axioms extension_count_divisor_sum
end
end Arxiv.«2211.10788».IndexFactorCensus
