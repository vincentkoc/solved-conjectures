import Green51StratifiedLineCoverage
import Green51UniformParallelClearance

/-! # Transporting the variable-width repair back to the prescribed slope -/

open scoped Pointwise

open Finset Green51LineProjection
open scoped Classical Pointwise

namespace Green51SharedLines

variable {H K : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H] [Field K]
    [DecidableEq K] [Fintype K] [CharP K 2]

theorem transport_bins (s : K) (Y : Finset (H × K)) (D T Z : Finset (H × (K × K))) (m b M R n : ℕ)
    (field : Fintype.card K=2^m) (two : ∀ h : H,h+h=0) (safe : ∀ x : K,(0,(x,s*x)) ∉ D)
    (clean : Disjoint (T+T) D) (allow : Disjoint Z D) (rows : ∀ z ∈ Z,project s z ∈ Y)
    (bound : ∀ j ∈ Y,(D.filter fun z => project s z=j).card ≤ 2^M)
    (axes : 2*(max b M+6) ≤ m) (count : Y.card ≤ D.card*R^2)
    (thin : 16*D.card*2^(b+6) ≤ 2^m) (small : Z.card < 2^n)
    (ambient : 8*D.card*(T.card+(M+1)*binSize m b D.card R n) ≤ Fintype.card (H × (K × K))) :
    ∃ W : Finset (H × (K × K)),T ⊆ W ∧ W.card ≤ T.card+(M+1)*binSize m b D.card R n ∧
      Disjoint (W+W) D ∧ Z ⊆ W+W := by
  classical
  let e : H × (K × K) ≃+ (H × K) × K := shear s
  let emb := e.toEquiv.toEmbedding
  have clear : Disjoint (T.map emb+T.map emb) (D.map emb) := by
    apply disjoint_left.mpr
    intro z hz hd
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hd
    exact disjoint_left.mp clean ((equiv_sum e T u).mp hz) hu
  have non : Disjoint (Z.map emb) (D.map emb) := by
    apply disjoint_left.mpr
    intro z hz hd
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    obtain ⟨v,hv,eq⟩ := mem_map.mp hd
    exact disjoint_left.mp allow hu (emb.injective eq ▸ hv)
  have vsize : Fintype.card (H × (K × K)) = Fintype.card ((H × K) × K) :=
    Fintype.card_congr e.toEquiv
  obtain ⟨C,inc,sz,sc,hit⟩ := fill_bins (D.map emb) (T.map emb) (Z.map emb) Y m b M R n
    field (fun z => Prod.ext (two _) (CharTwo.add_self_eq_zero _)) (zero_fibre safe) clear non
    (by intro z hz;obtain ⟨u,hu,rfl⟩ := mem_map.mp hz;exact rows u hu)
    (fun j hj => (shear_fibres s D j).le.trans (bound j hj)) axes
    (by simpa only [card_map] using count) (by simpa only [card_map] using thin)
    (by simpa only [card_map] using small) (by simpa only [card_map,←vsize] using ambient)
  obtain ⟨W,tw,wc,ww,cov⟩ := pull_extension e D T Z C inc sc hit
  exact ⟨W,tw,wc.le.trans (by simpa only [card_map] using sz),ww,cov⟩

end Green51SharedLines

#print axioms Green51SharedLines.transport_bins
