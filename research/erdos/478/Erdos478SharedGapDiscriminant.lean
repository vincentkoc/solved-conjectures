import Erdos478MixedReflectedFactors

/-! A single reflected specialization for an arbitrary assignment of torsion
and factorial slots. The discriminant of the original gap product keeps all
surviving factorial endpoints distinct, even across different lengths. -/
namespace Erdos478.PeriodWitness
open Finset Polynomial EffectiveResolvent ReflectedOrbit

theorem mixed_splitting {I : Type} [Fintype I] [Nonempty I] (r : I ↪ ℕ) (b : I → Bool)
    (hpos : ∀ i, 0<r i) (U C : ℕ) (hU : ∀ i, 2*r i+1≤U) (hC : 0<C)
    (method : RootPrimeBound) :
    let N := ∑ i,r i
    let D := ∏ i,(2*r i)^(r i)
    let V := wordBound N D U
    ∃ e≤∏ i,2^(r i)*(r i).factorial, ∃ p≤method.bound e V ((C*(2*U)^((2*N)^2))*(2*V)^(D^2)),
      p.Prime ∧ ¬p∣C ∧ (∀ i,(factor (ZMod p) (b i) (r i)).Splits) ∧ (evenGapProduct (ZMod p) r).Separable := by
  classical
  let N := ∑ i, r i
  let G := evenGapProduct ℤ r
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
  have hg := product_degree r hpos ℤ
  have hh : (G.map (Int.castRingHom ℂ)).Separable := (product_map r (Int.castRingHom ℂ)).symm ▸ hs
  obtain ⟨g,hg'⟩ := enumerate_roots _ (hg.monic.map _) (IsAlgClosed.splits _) hh
    ((hg.monic.natDegree_map _).trans hg.natDegree_eq)
  have norm_root (i : I) (x : ℂ) (h : (descPochhammer ℂ (2*r i)-1).IsRoot x) : ‖x‖ ≤ U :=
    (gap_root_norm (hk i) h).trans (by exact_mod_cast hU i)
  have gu (l) : ‖g l‖ ≤ U := by
    have hz : (G.map (Int.castRingHom ℂ)).IsRoot (g l) := by
      rw [hg']; simp only [IsRoot.def,eval_prod,eval_sub,eval_X,eval_C]
      exact prod_eq_zero (mem_univ l) (sub_self _)
    change ((evenGapProduct ℤ r).map _).eval (g l) = 0 at hz
    rw [product_map,evenGapProduct,eval_prod,Finset.prod_eq_zero_iff] at hz
    obtain ⟨i,_,hi⟩ := hz
    exact norm_root i _ hi
  obtain ⟨hb,hb'⟩ := bad_bound G g hg' U hU' gu
  choose a v ha hv hu using fun i ↦ paired_factor (b i) (r i) U (hpos i) (hU i)
    (hs.of_dvd (Finset.dvd_prod_of_mem _ (mem_univ i)))
  have hcard : Fintype.card (Σ i,Fin (r i))=N := by simp [N,Fintype.card_sigma]
  obtain ⟨e,he,p,hp,hprime,havoid,m,factors⟩ := reflected_prime_factorization r (hcard ▸ hN)
    (fun i ↦ factor ℤ (b i) (r i)) a ha v (fun i ↦ center (b i) (r i)) hv method U (C*(bad G).natAbs) hU'
    (Nat.mul_pos hC hb) hu
  let : Fact p.Prime := ⟨hprime⟩
  have simple : (evenGapProduct (ZMod p) r).Separable := by
    rw [← product_map r (Int.castRingHom (ZMod p))]
    exact separable_at_good_prime G (by have := hg.natDegree_eq; change G.natDegree = 2*N at this; omega) p
      (fun h => havoid (dvd_mul_of_dvd_right h C))
  have split (i : I) : (factor (ZMod p) (b i) (r i)).Splits := by
    rw [←map_factor (Int.castRingHom (ZMod p)),factors]
    exact Splits.prod (fun _ _ => (Splits.X_sub_C _).mul (Splits.X_sub_C _))
  rw [hcard] at hp
  refine ⟨e,he,p,hp.trans (method.mono _ _ ?_),hprime,fun h ↦ havoid (dvd_mul_of_dvd_left h _),split,simple⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by simpa [N] using hb'))

#print axioms mixed_splitting
end Erdos478.PeriodWitness
