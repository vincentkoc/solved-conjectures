import Green51TriangularPlaneShear
import Green51LineRepairIterations

/-! # Clearing a prescribed union of parallel fibres -/

open scoped Pointwise

open Finset Green51LineProjection
open scoped Classical Pointwise

namespace Green51SharedLines

theorem equiv_sum {V P : Type*} [AddCommGroup V] [DecidableEq V] [AddCommGroup P]
    [DecidableEq P] (e : V ≃+ P) (T : Finset V) (z : V) :
    e z ∈ T.map e.toEquiv.toEmbedding + T.map e.toEquiv.toEmbedding ↔ z ∈ T+T := by
  constructor
  · intro hit
    obtain ⟨u,hu,v,hv,eq⟩ := mem_add.mp hit
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact mem_add.mpr ⟨a,ha,b,hb,e.injective ((e.map_add ..).trans eq)⟩
  · intro hit
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hit
    exact mem_add.mpr ⟨_,mem_map.mpr ⟨a,ha,rfl⟩,_,mem_map.mpr ⟨b,hb,rfl⟩,(e.map_add ..).symm⟩

theorem pull_extension {V P : Type*} [AddCommGroup V] [DecidableEq V] [AddCommGroup P]
    [DecidableEq P] (e : V ≃+ P) (D T Z : Finset V) (C : Finset P)
    (inc : T.map e.toEquiv.toEmbedding ⊆ C) (clean : Disjoint (C+C) (D.map e.toEquiv.toEmbedding))
    (hit : Z.map e.toEquiv.toEmbedding ⊆ C+C) :
    ∃ W : Finset V,T ⊆ W ∧ W.card=C.card ∧ Disjoint (W+W) D ∧ Z ⊆ W+W := by
  let W := C.map e.symm.toEquiv.toEmbedding
  have rep (z : V) : z ∈ W+W ↔ e z ∈ C+C := by
    simpa only [AddEquiv.symm_apply_apply] using equiv_sum e.symm C (e z)
  refine ⟨W,?_,card_map _,disjoint_left.mpr (fun {_} hz d => disjoint_left.mp clean ((rep _).mp hz)
    (mem_map.mpr ⟨_,d,rfl⟩)),fun z hz => (rep z).mpr (hit (mem_map.mpr ⟨z,hz,rfl⟩))⟩
  intro z hz
  exact mem_map.mpr ⟨e z,inc (mem_map.mpr ⟨z,hz,rfl⟩),e.symm_apply_apply z⟩

variable {H K : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H] [Field K]
    [DecidableEq K] [Fintype K] [CharP K 2]

theorem parallel_clear (s : K) (A B : Finset K) (full : A+B=univ) (Y : Finset (H × K))
    (D T Z : Finset (H × (K × K))) (two : ∀ h : H,h+h=0)
    (safe : ∀ x : K,(0,(x,s*x)) ∉ D) (clean : Disjoint (T+T) D) (allow : Disjoint Z D)
    (rows : ∀ z ∈ Z,project s z ∈ Y)
    (h k n : ℕ) (kp : 0 < k) (fib : ∀ j ∈ Y,(D.filter fun z => project s z=j).card ≤ h)
    (room : (2*D.card*(Fintype.card Kˣ*B.card)+h*((A-A).card+(B-B).card)*Fintype.card K)*(2*k)
      ≤ Fintype.card Kˣ*Fintype.card K)
    (cap : 2*D.card*(T.card+n*(A.card+Y.card*B.card))*(2*k) ≤ Fintype.card (H × (K × K)))
    (small : Z.card < k^n) :
    ∃ W : Finset (H × (K × K)),T ⊆ W ∧ W.card ≤ T.card+n*(A.card+Y.card*B.card) ∧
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
  obtain ⟨C,inc,sz,sc,hit⟩ := fill_rows full Y (D.map emb)
    (fun z => Prod.ext (two _) (CharTwo.add_self_eq_zero _)) (zero_fibre safe)
    h k kp (fun j hj => (shear_fibres s D j).le.trans (fib j hj))
    (by simpa only [card_map] using room) n (T.map emb) (Z.map emb) clear
    (by intro z hz; obtain ⟨u,hu,rfl⟩ := mem_map.mp hz;exact rows u hu) non
    (by simpa only [card_map,←vsize] using cap) (by simpa only [card_map] using small)
  obtain ⟨W,tw,wc,ww,cov⟩ := pull_extension e D T Z C inc sc hit
  exact ⟨W,tw,wc.le.trans (by simpa only [card_map] using sz),ww,cov⟩

end Green51SharedLines

#print axioms Green51SharedLines.equiv_sum
#print axioms Green51SharedLines.pull_extension
#print axioms Green51SharedLines.parallel_clear
