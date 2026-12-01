import Erdos478MarkedReflectedSpecialization
import Erdos478CyclotomicReductionOrders

/-! All original reflected factors split while the observation prime lies
in a prescribed congruence class one. -/
namespace Erdos478.CyclotomicWitness
open Polynomial Finset EffectiveResolvent ReflectedOrbit
noncomputable section

theorem marked_factorization {I : Type} [Fintype I] (r : I → ℕ)
    (f : I → ℤ[X]) (a : (i : I) → Fin (2*r i) ↪ ℂ)
    (hf : ∀ i,(f i).map (Int.castRingHom ℂ)=∏ j,(X-C (a i j)))
    (v : (i : I) → Fin (r i) × Bool ≃ Fin (2*r i)) (c : I → ℤ)
    (pair : ∀ i j,a i (v i (j,true))=(c i:ℂ)-a i (v i (j,false)))
    (method : RootPrimeBound) (U B h : ℕ) (hU : 0<U) (hB : 0<B) (hh : 1 < h)
    (size : ∀ i j,‖a i j‖≤U) :
    let D := h*(∏ i,(2*r i)^(r i))
    let V := wordBound (Fintype.card (Σ i,Fin (r i))+1) D U
    ∃ e ≤ h.totient*(∏ i,2^(r i)*(r i).factorial),∃ p ≤ method.bound e V ((B*h)*(2*V)^(D^2)),
      p.Prime ∧ ¬p∣B ∧ h∣p-1 ∧ ∃ m : (i : I) → Fin (r i) → ℤ,∀ i,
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
  have deg (M : ℕ) : (minpoly ℤ (wordValue (M:ℂ) (fun l => (b (E l).1 (t l):ℂ)))).natDegree ≤
      ∏ i,2^(r i)*(r i).factorial := separator_pair_degree r E f a mon hf v c pair M
  obtain ⟨e,de,p,ce,hp,away,Q,maxQ,zero,⟨z,hit⟩,rep⟩ := marked_specialization hh
    method d (fun l => f (E l).1) (fun l => b (E l).1) (fun l => split (E l).1) t U (B*h) _ hU
    (Nat.mul_pos hB (by omega)) (fun l j => size (E l).1 j) deg
  have wd : Fintype.card (Word d)=∏ i,(2*r i)^(r i) := by
    change Fintype.card ((l : Fin (Fintype.card T)) → Fin (d l))=_
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc ∏ l,d l = ∏ z : T,2*r z.1 := Fintype.prod_equiv E _ _ (fun _ => rfl)
         _ = _ := by rw [Fintype.prod_sigma]; simp
  rw [wd] at ce
  let : Fact p.Prime := ⟨hp⟩
  have order := reduced_order Q zero (by omega : 0<h) (fun hd => away (dvd_mul_of_dvd_right hd B))
    (integralPoint h (by omega)) (primitive_integral (by omega)) z hit
  have lifts (y : T) : ∃ m : ℤ,b y.1 (v y.1 (y.2,false))-(m:O)∈Q := by
    obtain ⟨l,rfl⟩ := E.surjective y
    exact rep l
  choose m hm using (fun i k => lifts ⟨i,k⟩)
  refine ⟨e,de,p,ce,hp,fun hd => away (dvd_mul_of_dvd_left hd h),order,m,fun i => reduce_pair_factors Q zero (f i) (fun x => b i (v i x)) (c i) ?_ ?_ (m i) (hm i)⟩
  · exact (split i).trans (Fintype.prod_equiv (v i) _ _ (fun _ => rfl)).symm
  · exact fun k => Subtype.ext (pair i k)

theorem marked_even_deficit {I : Type} [Fintype I] [Nonempty I] (r : I ↪ ℕ)
    (hpos : ∀ i, 0 < r i) (U C h : ℕ) (hU : ∀ i,2*r i+1≤U) (hC : 0 < C) (modLarge : 1 < h)
    (method : RootPrimeBound) :
    let N := ∑ i,r i
    let D := h*∏ i,(2*r i)^(r i)
    let V := wordBound (N+1) D U
    ∃ e ≤ h.totient*(∏ i,2^(r i)*(r i).factorial),
      ∃ p ≤ method.bound e V (((C*(2*U)^((2*N)^2))*h)*(2*V)^(D^2)),
      p.Prime ∧ ¬p∣C ∧ h∣p-1 ∧ (evenGapProduct (ZMod p) r).Splits ∧
      (evenGapProduct (ZMod p) r).Separable ∧
      ((Ico 1 p).image (fun i ↦ i.factorial%p)).card+2*N ≤ p-1 := by
  classical
  let N := ∑ i, r i
  let G := evenGapProduct ℤ r
  let f (i : I) := descPochhammer ℤ (2*r i)-1
  let k : I ↪ ℕ := ⟨fun i => 2*r i,fun i j h => r.injective (by dsimp at h; omega)⟩
  have hk (i : I) : 0<2*r i := by have := hpos i; omega
  have hN : 0<N := Finset.sum_pos (fun i _ => hpos i) univ_nonempty
  have hU' : 0<U := by have := hU (Classical.arbitrary I); omega
  have hs : (evenGapProduct ℂ r).Separable := by
    have h := GapFamilies.separable_gap_family (univ.map k) (by
      intro m hm
      obtain ⟨i,_,rfl⟩ := mem_map.mp hm
      exact hk i)
    have hh := h.map (f := algebraMap ℚ ℂ)
    simpa only [evenGapProduct,Finset.prod_map,show ∀ i, k i = 2*r i from fun _ => rfl,Polynomial.map_prod,
      Polynomial.map_sub,descPochhammer_map,Polynomial.map_one] using hh
  have hg := PeriodWitness.product_degree r hpos ℤ
  have hh : (G.map (Int.castRingHom ℂ)).Separable := (PeriodWitness.product_map r (Int.castRingHom ℂ)).symm ▸ hs
  obtain ⟨g,hg'⟩ := enumerate_roots _ (hg.monic.map _) (IsAlgClosed.splits _) hh
    ((hg.monic.natDegree_map _).trans hg.natDegree_eq)
  have norm_root (i : I) (x : ℂ) (h : (descPochhammer ℂ (2*r i)-1).IsRoot x) : ‖x‖ ≤ U :=
    (gap_root_norm (hk i) h).trans (by exact_mod_cast hU i)
  have gu (l) : ‖g l‖ ≤ U := by
    have hz : (G.map (Int.castRingHom ℂ)).IsRoot (g l) := by
      rw [hg']; simp only [IsRoot.def,eval_prod,eval_sub,eval_X,eval_C]
      exact prod_eq_zero (mem_univ l) (sub_self _)
    change ((evenGapProduct ℤ r).map _).eval (g l) = 0 at hz
    rw [PeriodWitness.product_map,evenGapProduct,eval_prod,Finset.prod_eq_zero_iff] at hz
    obtain ⟨i,_,hi⟩ := hz
    exact norm_root i _ hi
  obtain ⟨hb,hb'⟩ := bad_bound G g hg' U hU' gu
  have hsingle (i : I) := enumerate_roots (descPochhammer ℂ (2*r i)-1) (PeriodWitness.gap_degree ℂ (hk i)).monic
    (IsAlgClosed.splits _) (hs.of_dvd (Finset.dvd_prod_of_mem _ (mem_univ i))) (PeriodWitness.gap_degree ℂ (hk i)).natDegree_eq
  choose a ha using hsingle
  have hu (i l) : ‖a i l‖ ≤ U := by
    apply norm_root i
    rw [ha]; simp only [IsRoot.def,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_univ l) (sub_self _)
  choose v hv using fun i => paired_even_gap_indices (r i) (by norm_num : (2:ℂ)≠0) (a i) (ha i)
  have hf (i) : (f i).map (Int.castRingHom ℂ) = ∏ l, (X-Polynomial.C (a i l)) := by simpa [f] using ha i
  have hcard : Fintype.card (Σ i,Fin (r i))=N := by simp [N,Fintype.card_sigma]
  obtain ⟨e,he,p,hp,hprime,havoid,order,m,factors⟩ := marked_factorization r f a hf v
    (fun i => (2*r i:ℕ)-1) (fun i l => by simpa using hv i l) method U (C*(bad G).natAbs) h hU'
    (Nat.mul_pos hC hb) modLarge hu
  let : Fact p.Prime := ⟨hprime⟩
  have simple : (evenGapProduct (ZMod p) r).Separable := by
    rw [← PeriodWitness.product_map r (Int.castRingHom (ZMod p))]
    exact separable_at_good_prime G (by have := hg.natDegree_eq; change G.natDegree = 2*N at this; omega) p
      (fun h => havoid (dvd_mul_of_dvd_right h C))
  have split : (evenGapProduct (ZMod p) r).Splits := by
    apply Splits.prod
    intro i _
    have lit : ((f i).map (Int.castRingHom (ZMod p))).Splits := by
      rw [factors]
      exact Splits.prod (fun _ _ => (Splits.X_sub_C _).mul (Splits.X_sub_C _))
    simpa [f,Polynomial.map_sub,descPochhammer_map] using lit
  have count : ((Ico 1 p).image (fun i => i.factorial % p)).card +
      (evenGapProduct (ZMod p) r).roots.toFinset.card ≤ p-1 := by
    apply FallingGap.card_add_gap_endpoints
    intro z hz
    have hh := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
    change (evenGapProduct (ZMod p) r).eval z = 0 at hh
    rw [evenGapProduct,eval_prod,Finset.prod_eq_zero_iff] at hh
    obtain ⟨i,_,hi⟩ := hh
    exact ⟨2*r i,by have := hpos i; omega,hi⟩
  rw [Multiset.toFinset_card_of_nodup (nodup_roots simple),← split.natDegree_eq_card_roots,
    (PeriodWitness.product_degree r hpos (ZMod p)).natDegree_eq] at count
  rw [hcard] at hp
  refine ⟨e,he,p,hp.trans (method.mono _ _ ?_),hprime,fun h => havoid (dvd_mul_of_dvd_left h _),order,split,simple,count⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by simpa [N] using hb')))


#print axioms marked_even_deficit
#print axioms marked_factorization
end
end Erdos478.CyclotomicWitness
