import Erdos478ShortEndpointFactors

/-! A factorial gap resultant controlled by endpoint displacement rather than the second gap length. -/
namespace Erdos478.EndpointSpacing
open Finset Polynomial LocalSpacing
noncomputable section

theorem localized_resultant {k l t h r : ℕ} (hk : 0<k) (hl : 0<l)
    (kh : k≤h) (lh : t+l≤h) (ht : t≤r) (left : k≤t+l+r) (right : t+l≤k+r) :
    (gapResultant k k (t+l) l).natAbs ≤ (2*(h+1)^(2*r))^k := by
  let f := translatedGap ℂ k k
  let g := translatedGap ℂ (t+l) l
  let U := segment 0 k \ segment t l
  let V := segment t l \ segment 0 k
  let P (z : ℂ) := ∏ j∈U,(z+(j:ℂ))
  let Q (z : ℂ) := ∏ j∈V,(z+(j:ℂ))
  let B := 2*((h:ℝ)+1)^(2*r)
  have df := translated_degree ℂ k hk
  have dg := translated_degree ℂ (t+l) hl
  have sf : f.Splits := IsAlgClosed.splits f
  have nc : f.roots.card=k := sf.natDegree_eq_card_roots.symm.trans df.natDegree_eq
  have res : (gapResultant k k (t+l) l : ℂ) = (f.roots.map g.eval).prod := by
    apply (map_gapResultant ..).trans
    have e := resultant_eq_prod_eval f g l dg.natDegree_eq.le sf
    rw [show f.leadingCoeff=1 from df.monic,one_pow,one_mul] at e
    simpa only [f,g,df.natDegree_eq] using e
  have us : U⊆segment 0 k := sdiff_subset
  have vs : V⊆segment t l := sdiff_subset
  have top {t' k' j : ℕ} (hj : j∈segment t' k') : j≤t'+k' := by
    exact Nat.le_of_lt_succ (mem_Ico.mp hj).2
  have sizes := endpoint_difference_sizes ht left right
  have unit : ‖(f.roots.map P).prod‖=1 := segment_factor_unit hk U us
  have bound (z : ℂ) (hz : z∈f.roots) : ‖g.eval z*P z‖≤B := by
    have root := isRoot_of_mem_roots hz
    have up := short_factor_bound hk kh U sizes.1
      (fun j hj => (show j≤k by simpa using top (us hj)).trans kh) root
    have vp := short_factor_bound hk kh V (sizes.2.trans (by omega : r≤2*r))
      (fun j hj => (top (vs hj)).trans lh) root
    have e : g.eval z*P z=Q z-P z := cancel_at_root k l t root
    rw [e]
    apply (norm_sub_le ..).trans
    dsimp only [B,P,Q]
    linarith
  have hb := Multiset.prod_map_le_prod_map₀ (s:=f.roots)
    (fun z => ‖g.eval z*P z‖) (fun _ => B) (fun z _ => norm_nonneg _) bound
  have fin : ‖(gapResultant k k (t+l) l:ℂ)‖≤B^k := calc
    _ = ‖(f.roots.map (fun z => g.eval z*P z)).prod‖ := by
      rw [res,Multiset.prod_map_mul,norm_mul,unit,mul_one]
    _ ≤ _ := by rw [norm_root_product];simpa [nc] using hb
  rw [Complex.norm_intCast,←Int.cast_abs,←Int.natCast_natAbs] at fin
  dsimp only [B] at fin
  exact_mod_cast fin

#print axioms localized_resultant
end
end Erdos478.EndpointSpacing
