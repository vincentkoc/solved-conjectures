import Green51MixedAddressRows

/-! # Repeated coordinate rows with a prescribed number of Hamming addresses -/

open scoped Pointwise

open Finset Green50Downsets Green51TopLayers Green51PopularLayers Green53ParityThreshold
open scoped Classical
namespace Green51MixedHamming

noncomputable def labels {m s K l : ℕ} (allocation : 2^s=m*K+l) :
    Cube s ≃ ((Fin m × Fin K) ⊕ Fin l) := Fintype.equivOfCardEq (by
  simpa [Green50Downsets.Cube] using allocation)

noncomputable def rows {m s K l : ℕ} (allocation : 2^s=m*K+l) (B : Finset (Cube m)) (y : Cube s) :
    Finset (Cube m) := Sum.elim (fun i : Fin m × Fin K => plane i.1) (fun _ => B) (labels allocation y)

theorem volume_identity {m s K l : ℕ} (allocation : 2^s=m*K+l) (B : Finset (Cube m)) :
    2*(table (rows allocation B)).card=m*K*2^m+l*(2*B.card) := by
  rw [volume,mul_sum]
  let f : (Fin m × Fin K) ⊕ Fin l → ℕ := fun z =>
    2*(Sum.elim (fun i : Fin m × Fin K => plane i.1) (fun _ => B) z).card
  change (∑ y, f (labels allocation y))=_
  rw [Equiv.sum_comp,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [f,plane_mass]; ring

theorem pair_identity {m s K l : ℕ} (allocation : 2^s=m*K+l) (B : Finset (Cube m)) (v : Cube m)
    (absent : (representatives B v).card=0) :
    2*((table (rows allocation B)).filter fun p => (v,0)+p∈table (rows allocation B)).card=
      (zeros v).card*K*2^m := by
  rw [starts,mul_sum]
  let f : (Fin m × Fin K) ⊕ Fin l → ℕ := fun z =>
    2*(representatives (Sum.elim (fun i : Fin m × Fin K => plane i.1) (fun _ => B) z) v).card
  change (∑ y, f (labels allocation y))=_
  rw [Equiv.sum_comp,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [f,Sum.elim_inl,Sum.elim_inr,plane_pairs,absent,mul_zero,sum_const_zero,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [zeros,card_filter,sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : v i=0 <;> simp [h]

end Green51MixedHamming

#print axioms Green51MixedHamming.labels
#print axioms Green51MixedHamming.rows
#print axioms Green51MixedHamming.volume_identity
#print axioms Green51MixedHamming.pair_identity
