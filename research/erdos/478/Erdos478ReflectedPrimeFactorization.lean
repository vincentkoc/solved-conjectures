import Erdos478ReflectedResolventWord
import Erdos478PairedResidueFactors

/-! A simultaneous prime with explicit reflected factors and the true orbit degree in its ceiling. -/
namespace Erdos478.ReflectedOrbit
open Polynomial Finset EffectiveResolvent
noncomputable section

theorem reflected_prime_factorization {I : Type} [Fintype I] (r : I → ℕ)
    (hn : 0<Fintype.card (Σ i,Fin (r i))) (f : I → ℤ[X])
    (a : (i : I) → Fin (2*r i) ↪ ℂ)
    (hf : ∀ i,(f i).map (Int.castRingHom ℂ)=∏ j,(X-C (a i j)))
    (v : (i : I) → Fin (r i) × Bool ≃ Fin (2*r i)) (c : I → ℤ)
    (pair : ∀ i j,a i (v i (j,true))=(c i:ℂ)-a i (v i (j,false)))
    (method : RootPrimeBound) (U B : ℕ) (hU : 0<U) (hB : 0<B) (size : ∀ i j,‖a i j‖≤U) :
    let D := ∏ i,(2*r i)^(r i)
    let V := wordBound (Fintype.card (Σ i,Fin (r i))) D U
    ∃ e≤∏ i,2^(r i)*(r i).factorial,∃ p≤method.bound e V (B*(2*V)^(D^2)),
      p.Prime ∧ ¬p∣B ∧ ∃ m : (i : I) → Fin (r i) → ℤ,∀ i,
      (f i).map (Int.castRingHom (ZMod p))=
        ∏ j,(X-C (m i j:ZMod p))*(X-C ((c i:ZMod p)-m i j)) := by
  classical
  let O := integralClosure ℤ ℂ
  let inc : O →ₐ[ℤ] ℂ := (integralClosure ℤ ℂ).val
  have inc_inj : Function.Injective inc := Subtype.val_injective
  have mon (i) : (f i).Monic := (Function.Injective.monic_map_iff (f:=Int.castRingHom ℂ)
    Int.cast_injective).mpr (hf i ▸ monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _))
  let b (i : I) : Fin (2*r i) ↪ O := ⟨fun j => ⟨a i j,by
    refine ⟨f i,mon i,?_⟩
    change (f i).eval₂ (Int.castRingHom ℂ) (a i j)=0
    rw [←eval_map,hf,eval_prod]
    exact Finset.prod_eq_zero (mem_univ j) (by simp)⟩,
    fun _ _ h => (a i).injective (congrArg Subtype.val h)⟩
  have split (i) : (f i).map (Int.castRingHom O)=∏ j,(X-C (b i j)) := by
    apply Polynomial.map_injective inc.toRingHom inc_inj
    simpa only [Polynomial.map_map,RingHom.ext_int (inc.toRingHom.comp _) (Int.castRingHom ℂ),
      Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,show ∀ j,inc.toRingHom (b i j)=a i j from fun _ => rfl] using hf i
  let T := Σ i,Fin (r i)
  let E := (Fintype.equivFin T).symm
  let d (l : Fin (Fintype.card T)) := 2*r (E l).1
  let t (l) : Fin (d l) := v (E l).1 ((E l).2,false)
  have deg (M : ℕ) : (minpoly ℤ (wordValue (M:O) (fun l => b (E l).1 (t l)))).natDegree ≤
      ∏ i,2^(r i)*(r i).factorial := by
    rw [←minpoly.algHom_eq inc inc_inj]
    have h := separator_pair_degree r E f a mon hf v c pair M
    simpa only [wordValue,map_sum,map_mul,map_pow,map_natCast,
      show ∀ l,inc (b (E l).1 (t l))=a (E l).1 (v (E l).1 ((E l).2,false)) from fun _ => rfl] using h
  obtain ⟨e,de,p,ce,hp,away,Q,maxQ,zero,rep⟩ := orbit_bounded_specialization inc.toRingHom inc_inj
    method hn d (fun l => f (E l).1) (fun l => b (E l).1) (fun l => split (E l).1) t U B _ hU hB
    (fun l j => size (E l).1 j) deg
  have wd : Fintype.card (Word d)=∏ i,(2*r i)^(r i) := by
    change Fintype.card ((l : Fin (Fintype.card T)) → Fin (d l))=_
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc ∏ l,d l = ∏ z : T,2*r z.1 := Fintype.prod_equiv E _ _ (fun _ => rfl)
         _ = _ := by rw [Fintype.prod_sigma]; simp
  rw [wd] at ce
  let : Fact p.Prime := ⟨hp⟩
  have lifts (y : T) : ∃ m : ℤ,b y.1 (v y.1 (y.2,false))-(m:O)∈Q := by
    obtain ⟨l,rfl⟩ := E.surjective y
    exact rep l
  choose m hm using (fun i k => lifts ⟨i,k⟩)
  refine ⟨e,de,p,ce,hp,away,m,fun i => reduce_pair_factors Q zero (f i) (fun x => b i (v i x)) (c i) ?_ ?_ (m i) (hm i)⟩
  · exact (split i).trans (Fintype.prod_equiv (v i) _ _ (fun _ => rfl)).symm
  · exact fun k => Subtype.ext (pair i k)

#print axioms reflected_prime_factorization
end
end Erdos478.ReflectedOrbit