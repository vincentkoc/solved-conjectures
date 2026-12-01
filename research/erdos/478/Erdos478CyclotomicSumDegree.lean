import Erdos478FourfoldProgressionDeficit

/-! Adding one cyclotomic coordinate to a reflected word costs at most
the product of the two degrees. The integral witness is a weighted resultant. -/
namespace Erdos478.CyclotomicWitness
open Finset Polynomial EffectiveResolvent

theorem weighted_root_degree {I J : Type*} [Fintype I] [Fintype J] (f g : ℤ[X])
    (a : I → ℂ) (b : J → ℂ) (h : f.map (Int.castRingHom ℂ)=∏ i,(X-C (a i)))
    (k : g.map (Int.castRingHom ℂ)=∏ j,(X-C (b j))) (M : ℤ) (i : I) (j : J) :
    (minpoly ℤ (a i+(M:ℂ)*b j)).natDegree≤Fintype.card I*Fintype.card J := by
  classical
  let W := weightedSum f g M (Fintype.card I) (Fintype.card J)
  have split : W.map (Int.castRingHom ℂ)=∏ y : J,∏ x : I,(X-C (a x+(M:ℂ)*b y)) := by
    rw [show W=weightedSum f g M _ _ from rfl,map_weightedSum,h,k]
    exact weightedSum_factors a b (M:ℂ)
  have mon : W.Monic := (Function.Injective.monic_map_iff (f:=Int.castRingHom ℂ) Int.cast_injective).mpr
    (split ▸ monic_prod_of_monic _ _ (fun _ _ ↦ monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)))
  have degree : W.natDegree=Fintype.card I*Fintype.card J := by
    rw [←mon.natDegree_map (Int.castRingHom ℂ),split]
    let G (y : J) := ∏ x : I,(X-C (a x+(M:ℂ)*b y))
    have monG (y : J) : (G y).Monic := monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)
    have degG (y : J) : (G y).natDegree=Fintype.card I := by
      dsimp only [G]
      rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
      simp only [natDegree_X_sub_C,sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id]
    change (∏ y,G y).natDegree=_
    rw [natDegree_prod_of_monic _ _ (fun y _ ↦ monG y)]
    simp [degG,mul_comm]
  have root : W.aeval (a i+(M:ℂ)*b j)=0 := by
    change W.eval₂ (Int.castRingHom ℂ) _=0
    rw [←eval_map,split,eval_prod]
    apply prod_eq_zero (mem_univ j)
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hz : IsIntegral ℤ (a i+(M:ℂ)*b j) := ⟨W,mon,root⟩
  exact (natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hz root) mon.ne_zero).trans degree.le

theorem minpoly_conjugates (z : ℂ) (hz : IsIntegral ℤ z) :
    ∃ a : Fin (minpoly ℤ z).natDegree ↪ ℂ, (minpoly ℤ z).map (Int.castRingHom ℂ)=∏ i,(X-C (a i)) ∧
      ∃ i,a i=z := by
  classical
  let g := minpoly ℤ z
  have mon : g.Monic := minpoly.monic hz
  have sepQ : (minpoly ℚ z).Separable := PerfectField.separable_of_irreducible (minpoly.irreducible (hz.tower_top (A:=ℚ)))
  have sep := sepQ.map (f:=algebraMap ℚ ℂ)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz,Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp _) (Int.castRingHom ℂ)] at sep
  obtain ⟨a,split⟩ := enumerate_roots (g.map (Int.castRingHom ℂ)) (mon.map _) (IsAlgClosed.splits _)
    sep (mon.natDegree_map _)
  refine ⟨a,split,?_⟩
  have root : (g.map (Int.castRingHom ℂ)).eval z=0 := (eval_map_algebraMap _ _).trans (minpoly.aeval ℤ z)
  rw [split,eval_prod,Finset.prod_eq_zero_iff] at root
  obtain ⟨i,_,hi⟩ := root
  exact ⟨i,(sub_eq_zero.mp (by simpa only [eval_sub,eval_X,eval_C] using hi)).symm⟩

theorem single_coordinate_cost (z w : ℂ) (hz : IsIntegral ℤ z) (hw : IsIntegral ℤ w) (M : ℤ) :
    (minpoly ℤ (z+(M:ℂ)*w)).natDegree≤(minpoly ℤ z).natDegree*(minpoly ℤ w).natDegree := by
  obtain ⟨a,ha,i,hi⟩ := minpoly_conjugates z hz
  obtain ⟨b,hb,j,hj⟩ := minpoly_conjugates w hw
  have h := weighted_root_degree (minpoly ℤ z) (minpoly ℤ w) a b ha hb M i j
  simpa only [hi,hj,Fintype.card_fin] using h

#print axioms minpoly_conjugates
#print axioms single_coordinate_cost
#print axioms weighted_root_degree
end Erdos478.CyclotomicWitness
