import Erdos478TorsionOrderCertificates

/-! Root certificates of the same degree and radius for the two types of
integral factor. The Boolean records which slots impose roots of unity. -/
namespace Erdos478.PeriodWitness
open Polynomial Finset EffectiveResolvent
noncomputable section

def factor (R : Type*) [CommRing R] (torsion : Bool) (r : ℕ) : R[X] :=
  if torsion then X^(2*r)-C 1 else descPochhammer R (2*r)-1

def center (torsion : Bool) (r : ℕ) : ℤ :=
  if torsion then 0 else (2*r : ℕ)-1

theorem gap_degree (R : Type*) [CommRing R] [IsDomain R] {k : ℕ} (hk : 0<k) :
    (descPochhammer R k-1).IsMonicOfDegree k := by
  have h : (descPochhammer R k).IsMonicOfDegree k := ⟨descPochhammer_natDegree R k,monic_descPochhammer R k⟩
  simpa [sub_eq_add_neg] using h.add_right (q := -(1:R[X])) (by simpa using hk)

theorem product_degree {I : Type*} [Fintype I] (r : I → ℕ) (hpos : ∀ i, 0<r i)
    (R : Type*) [CommRing R] [IsDomain R] : (evenGapProduct R r).IsMonicOfDegree (2*∑ i, r i) := by
  have hm (i) := gap_degree R (k := 2*r i) (by have := hpos i; omega)
  constructor
  · rw [evenGapProduct,natDegree_prod_of_monic _ _ (fun i _ => (hm i).monic),mul_sum]
    exact sum_congr rfl fun i _ => (hm i).natDegree_eq
  · exact monic_prod_of_monic _ _ (fun i _ => (hm i).monic)

theorem product_map {I : Type*} [Fintype I] (r : I → ℕ) {R K : Type*}
    [CommRing R] [CommRing K] (j : R →+* K) :
    (evenGapProduct R r).map j = evenGapProduct K r := by
  simp [evenGapProduct,Polynomial.map_prod,Polynomial.map_sub,descPochhammer_map]

theorem map_factor {R K : Type*} [CommRing R] [CommRing K] (j : R →+* K) (b : Bool) (r : ℕ) :
    (factor R b r).map j=factor K b r := by
  cases b <;> simp [factor,Polynomial.map_sub,descPochhammer_map]

theorem paired_factor (b : Bool) (r U : ℕ) (hr : 0<r) (bound : 2*r+1≤U)
    (simple : (descPochhammer ℂ (2*r)-1).Separable) :
    ∃ a : Fin (2*r) ↪ ℂ, ∃ v : Fin r × Bool ≃ Fin (2*r),
      (factor ℤ b r).map (Int.castRingHom ℂ)=∏ j,(X-C (a j)) ∧
      (∀ j,a (v (j,true))=(center b r:ℂ)-a (v (j,false))) ∧ ∀ j,‖a j‖≤U := by
  rw [map_factor]
  cases b with
  | true =>
    obtain ⟨a,v,hf,hv,hu⟩ := paired_unity r hr
    exact ⟨a,v,hf,by simpa [center] using hv,fun j ↦ (hu j).le.trans (by exact_mod_cast (show 1≤U by omega))⟩
  | false =>
    have hk : 0<2*r := by omega
    obtain ⟨a,ha⟩ := enumerate_roots (descPochhammer ℂ (2*r)-1) (gap_degree ℂ hk).monic
      (IsAlgClosed.splits _) simple (gap_degree ℂ hk).natDegree_eq
    obtain ⟨v,hv⟩ := paired_even_gap_indices r (by norm_num : (2:ℂ)≠0) a ha
    refine ⟨a,v,ha,by simpa [center] using hv,fun j ↦ (gap_root_norm hk ?_).trans (by exact_mod_cast bound)⟩
    rw [ha]
    simp only [IsRoot.def,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_univ j) (sub_self _)

#print axioms factor
#print axioms center
#print axioms gap_degree
#print axioms product_degree
#print axioms product_map
#print axioms map_factor
#print axioms paired_factor
end
end Erdos478.PeriodWitness
