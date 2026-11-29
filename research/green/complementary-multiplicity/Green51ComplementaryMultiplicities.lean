import Green51AffineMultiplicityGuarantee
import Green51AffineRareDifferences

/-! # Complementation of the exact-size affine multiplicity problem -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51AffinePopularity
open scoped Classical Pointwise
namespace Green51AffineMultiplicity

theorem complementary_pairs {n : ℕ} (A : Finset (Cube n)) (z : Cube n) :
    (representatives A z).card+2^n = (representatives Aᶜ z).card+2*A.card := by
  have same : agreement A z = agreement Aᶜ z := by
    ext x
    simp only [mem_agreement,mem_compl]
    tauto
  have a := agreement_count A z
  have b := agreement_count Aᶜ z
  rw [←same,card_compl,show Fintype.card (Cube n)=2^n by simp [Cube]] at b
  have cap : A.card ≤ 2^n := by simpa [Cube] using card_le_univ A
  omega

theorem complementary_capacity {n k b : ℕ} (hk : k ≤ 2^n) (half : 2^n ≤ 2*k) :
    capacity n k b = 2*k - 2^n + capacity n (2^n-k) b := by
  have low : 2*k-2^n+capacity n (2^n-k) b ≤ capacity n k b := by
    apply (iff_le hk).mp
    intro A size
    obtain ⟨S,live,dim,rich⟩ := attained n (2^n-k) b Aᶜ (by rw [card_compl,size]; simp [Cube])
    refine ⟨S,live,dim,fun z hz => ?_⟩
    have mass := complementary_pairs A z
    have lo := rich z hz
    omega
  have high : capacity n k b -(2*k-2^n) ≤ capacity n (2^n-k) b := by
    apply (iff_le (Nat.sub_le ..)).mp
    intro C size
    have cc : Cᶜ.card=k := by rw [card_compl,show Fintype.card (Cube n)=2^n by simp [Cube],size];omega
    obtain ⟨S,live,dim,rich⟩ := attained n k b Cᶜ cc
    refine ⟨S,live,dim,fun z hz => ?_⟩
    have mass := complementary_pairs Cᶜ z
    rw [compl_compl,cc] at mass
    have lo := rich z hz
    omega
  omega

theorem one_pair {n : ℕ} (A : Finset (Cube n)) (z : Cube n) :
    0 < (representatives A z).card ↔ z ∈ A+A := by
  constructor
  · intro p
    exact frequent_subset A 0 (mem_filter.mpr ⟨mem_univ _,p⟩)
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    apply card_pos.mpr
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
    rwa [add_right_comm,ZModModule.add_self,zero_add]

end Green51AffineMultiplicity

#print axioms Green51AffineMultiplicity.complementary_pairs
#print axioms Green51AffineMultiplicity.complementary_capacity
#print axioms Green51AffineMultiplicity.one_pair
