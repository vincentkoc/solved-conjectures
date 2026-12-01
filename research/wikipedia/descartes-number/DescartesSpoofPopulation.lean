import DescartesCofactorTotals
import HyperperfectFinitePopulation

/-! Separating smooth roots, roots with a repeated large prime, and prime fibers. -/

set_option pp.fullNames true

open Finset Real Nat
open HyperperfectNumber.Population (squareMultiples square_count)
namespace DescartesNumber.SpoofDensity

noncomputable def rootPopulation (e X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun a => Passes (a^e)

theorem finite_root_count {e X Y : ℕ} (he : e=1 ∨ e=2) (hy : 0<Y) (hxy : Y≤X) :
    ((rootPopulation e X).card:ℝ) ≤ (Nat.smoothNumbersUpTo X (Y+1)).card+
      X/(Y:ℝ)+ (X/Y:ℕ)*(4*Real.log (X/Y:ℕ)/Real.log 2)+
      (2*(X/Y:ℕ))*(1+Real.log (2*(X/Y:ℕ)))^2 := by
  classical
  let U := X/Y
  let F := (Icc 1 U).sigma fun u => primeFiber e u X
  let f := fun z : (Σ _ : ℕ, ℕ) => z.1*z.2
  have incl : rootPopulation e X ⊆ smoothNumbersUpTo X (Y+1) ∪ squareMultiples X Y ∪ F.image f := by
    intro n hn
    obtain ⟨iv,pass⟩ := mem_filter.mp hn
    obtain ⟨np,nx⟩ := mem_Icc.mp iv
    by_cases sm : n ∈ (Y+1).smoothNumbers
    · exact mem_union_left _ (mem_union_left _ (mem_smoothNumbersUpTo.mpr ⟨nx,sm⟩))
    rw [mem_smoothNumbers'] at sm
    push Not at sm
    obtain ⟨p,hp,pn,lower⟩ := sm
    have px := (Nat.le_of_dvd np pn).trans nx
    by_cases sq : p^2∣n
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨p,mem_Ioc.mpr ⟨by omega,px⟩,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,sq⟩⟩))
    obtain ⟨u,hu⟩ := pn
    have nu : n=u*p := hu.trans (mul_comm p u)
    have up : 0<u := by by_contra! no; simp [Nat.eq_zero_of_le_zero no,nu] at np
    have uy : u≤U := (Nat.le_div_iff_mul_le hy).mpr
      ((Nat.mul_le_mul_left u (by omega : Y≤p)).trans (nu ▸ nx))
    have free : ¬p∣u := by
      rintro ⟨v,hv⟩
      exact sq ⟨v,by rw [nu,hv];ring⟩
    exact mem_union_right _ (mem_image.mpr ⟨⟨u,p⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨up,uy⟩,
      mem_primeFiber.mpr ⟨hp.pos,px,hp,free,nu ▸ pass⟩⟩,nu.symm⟩)
  have cn := (card_le_card incl).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))
  have c : ((rootPopulation e X).card:ℝ) ≤ (smoothNumbersUpTo X (Y+1)).card+
      ((squareMultiples X Y).card:ℝ)+ ∑ u ∈ Icc 1 U, ((primeFiber e u X).card:ℝ) := by
    simpa only [F,card_sigma,Nat.cast_add,Nat.cast_sum] using
      (show ((rootPopulation e X).card:ℝ) ≤ ↑((smoothNumbersUpTo X (Y+1)).card+
        (squareMultiples X Y).card+F.card) by exact_mod_cast cn)
  have fibers := fiber_sum he U X
  have squares := square_count hy hxy
  dsimp [U] at fibers c
  linarith only [c,fibers,squares]

#print axioms DescartesNumber.SpoofDensity.finite_root_count
end DescartesNumber.SpoofDensity
