import Green51ShatteredFlatDeficit
import Green51LocalFlats

/-! # Shattering in every coordinate system for large binary families -/
open Finset Module Green51Shattering Green53ParityThreshold
open scoped Classical FinsetFamily Pointwise
namespace Green51QuotientExamples

/-- A weighted Sauer bound using the single integral binomial expansion of 9^n. -/
theorem weighted_sauer {n : ℕ} (A : Finset (Finset (Fin n))) :
    A.card * 8^(n-A.vcDim) ≤ 9^n := by
  let v := A.vcDim
  have le : v ≤ n := by
    apply Finset.sup_le
    intro T _
    simpa using T.card_le_univ
  have card : A.card ≤ ∑ i ∈ Iic v, n.choose i := by
    simpa [v] using A.card_le_card_shatterer.trans A.card_shatterer_le_sum_vcDim
  calc
    _ ≤ (∑ i ∈ Iic v, n.choose i) * 8^(n-v) := Nat.mul_le_mul_right _ card
    _ = ∑ i ∈ Iic v, n.choose i * 8^(n-v) := sum_mul ..
    _ ≤ ∑ i ∈ Iic v, n.choose i * 8^(n-i) := by
      apply sum_le_sum; intro i hi
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (mem_Iic.mp hi) n))
    _ ≤ ∑ i ∈ range (n+1), n.choose i * 8^(n-i) :=
      sum_le_sum_of_subset (fun i hi => mem_range.mpr (by have := mem_Iic.mp hi; omega))
    _ = 9^n := by simpa [mul_comm] using (add_pow (1:ℕ) 8 n).symm

theorem many_directions {n : ℕ} (hn : 200 ≤ n) (D : Finset (Fin n → F))
    (large : 2^(2*((n+2)/4)-2) ≤ D.card) : n < 10*(supports D).vcDim := by
  let v := (supports D).vcDim
  let b := 2*((n+2)/4)-2
  have card : 2^b ≤ (supports D).card := by simpa [b,supports] using large
  have bound := (Nat.mul_le_mul_right (8^(n-v)) card).trans (weighted_sauer (supports D))
  change 2^b*8^(n-v) ≤ 9^n at bound
  have exp : 2^(b+3*(n-v)) ≤ 9^n := by simpa only [pow_add,pow_mul,show (2:ℕ)^3=8 by decide] using bound
  have raised := Nat.pow_le_pow_left exp 11
  have nine : (9:ℕ)^11 ≤ 2^35 := by decide
  have power : 2^((b+3*(n-v))*11) ≤ 2^(35*n) := by
    rw [pow_mul,pow_mul]
    apply raised.trans
    rw [←pow_mul,Nat.mul_comm n 11,pow_mul]
    exact Nat.pow_le_pow_left nine _
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp power
  dsimp [b] at e
  change n < 10*v
  omega

theorem excess_in_every_frame {n : ℕ} (hn : 200 ≤ n) (D : Finset (Fin n → F))
    (large : 2^(2*((n+2)/4)-2) ≤ D.card)
    (small : maxCosetDim F (Fin n → F) (D:Set (Fin n → F)) ≤ 2) :
    D.card + 2^(n/10-2) ≤ (supports D).shatterer.card := by
  have big := many_directions hn D large
  obtain ⟨T,mem,sz⟩ : ∃ T ∈ (supports D).shatterer, n/10 < T.card := by
    by_contra! low
    have upper : (supports D).vcDim ≤ n/10 := Finset.sup_le low
    omega
  have charged := Green51Shattering.flat_defect D (mem_shatterer.mp mem)
    (by omega : 2<T.card) small
  have le : 2^(n/10-2) ≤ 2^(T.card-2-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega


theorem flat_bound_transport {n s : ℕ} (D : Finset (Fin n → F))
    (E : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (small : maxCosetDim F (Fin n → F) (D:Set (Fin n → F)) ≤ s) :
    maxCosetDim F (Fin n → F) (↑(D.image E) : Set (Fin n → F)) ≤ s := by
  by_contra! h
  obtain ⟨W,p,dim,sub⟩ := (Green51LocalFlats.le_iff_coset (Nat.zero_lt_succ s) _).mp h
  let V := W.map E.symm.toLinearMap
  have rank : finrank F V=s+1 := (LinearEquiv.finrank_map_eq E.symm W).trans dim
  have back : E.symm p +ᵥ (V:Set (Fin n → F)) ⊆ D := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hv
    have hit : p+w ∈ D.image E := sub ⟨w,hw,rfl⟩
    obtain ⟨x,hx,eq⟩ := mem_image.mp hit
    have e := congrArg E.symm eq
    simp only [LinearEquiv.symm_apply_apply,map_add] at e
    change E.symm p + E.symm w ∈ D
    rwa [←e]
  have lo := (Green51LocalFlats.le_iff_coset (Nat.zero_lt_succ s) _).mpr ⟨V,E.symm p,rank,back⟩
  exact (Nat.not_succ_le_self s) (lo.trans small)

theorem rotated_excess {n : ℕ} (hn : 200 ≤ n) (D : Finset (Fin n → F))
    (large : 2^(2*((n+2)/4)-2) ≤ D.card)
    (small : maxCosetDim F (Fin n → F) (D:Set (Fin n → F)) ≤ 2)
    (E : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    D.card + 2^(n/10-2) ≤ (supports (D.image E)).shatterer.card := by
  have eq := card_image_of_injective D E.injective
  simpa only [eq] using excess_in_every_frame hn (D.image E) (eq.symm ▸ large)
    (flat_bound_transport D E small)

end Green51QuotientExamples
#print axioms Green51QuotientExamples.flat_bound_transport
#print axioms Green51QuotientExamples.rotated_excess
#print axioms Green51QuotientExamples.weighted_sauer
#print axioms Green51QuotientExamples.many_directions
#print axioms Green51QuotientExamples.excess_in_every_frame
