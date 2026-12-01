import Mathlib.Tactic

/-! A constant multiplicity for ordered frames descends by one point.
The target has exactly |W|−k admissible choices for the extra image. -/
namespace Erdos722.CircleAgreementSets
open Finset
open scoped Classical
variable {V W : Type*}

noncomputable def uniformFrames (D : Finset (V ↪ W)) (k n : ℕ) : Prop :=
  ∀ (h : Fin k ↪ V) (j : Fin k ↪ W),(D.filter (fun v ↦ ∀ i,v (h i)=j i)).card=n

def prepend {k : ℕ} (h : Fin k ↪ V) (x : V) (hx : x∉Set.range h) : Fin (k+1) ↪ V :=
  (Equiv.embeddingFinSucc k V).symm ⟨h,x,hx⟩

theorem prepend_agree {k : ℕ} (h : Fin k ↪ V) (j : Fin k ↪ W) (x : V) (y : W)
    (hx : x∉Set.range h) (hy : y∉Set.range j) (v : V ↪ W) :
    (∀ i,v (prepend h x hx i)=prepend j y hy i) ↔ (∀ i,v (h i)=j i) ∧ v x=y := by
  refine ⟨fun all ↦ ⟨fun i ↦ all i.succ,all 0⟩,?_⟩
  rintro ⟨tail,head⟩ i
  exact Fin.cases head tail i

theorem descend_frames [Fintype V] [Fintype W] (D : Finset (V ↪ W)) {k n : ℕ}
    (room : k<Fintype.card V) (hD : uniformFrames D (k+1) n) :
    uniformFrames D k ((Fintype.card W-k)*n) := by
  classical
  intro h j
  obtain ⟨x,_,nx⟩ := exists_mem_notMem_of_card_lt_card
    (s:=univ.map h) (t:=univ) (by simpa using room)
  have hx : x∉Set.range h := fun ⟨i,eq⟩ ↦ nx (mem_map.mpr ⟨i,mem_univ _,eq⟩)
  let T := D.filter (fun v ↦ ∀ i,v (h i)=j i)
  let B := univ \ (univ.map j)
  have maps : (T : Set (V ↪ W)).MapsTo (fun v : V ↪ W ↦ v x) (B : Set W) := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro hy
    obtain ⟨i,_,eq⟩ := mem_map.mp hy
    exact hx ⟨i,v.injective (((mem_filter.mp hv).2 i).trans eq)⟩
  have count (y : W) (hy : y∈B) : (T.filter (fun v ↦ v x=y)).card=n := by
    have hy' : y∉Set.range j := fun ⟨i,e⟩ ↦ (mem_sdiff.mp hy).2 (mem_map.mpr ⟨i,mem_univ _,e⟩)
    have same : T.filter (fun v ↦ v x=y)=D.filter (fun v ↦ ∀ i,v (prepend h x hx i)=prepend j y hy' i) := by
      ext v
      simp only [T,mem_filter,prepend_agree,and_assoc]
    exact (congrArg card same).trans (hD _ _)
  refine (card_eq_sum_card_fiberwise maps).trans ?_
  rw [sum_congr rfl count,sum_const,nsmul_eq_mul,Nat.cast_id]
  simp [B,card_sdiff_of_subset (subset_univ _)]

theorem frames_on_set {k n : ℕ} (D : Finset (V ↪ W)) (hD : uniformFrames D k n)
    (X : Finset V) (size : X.card=k) (u : V ↪ W) :
    (D.filter (fun v ↦ ∀ x∈X,v x=u x)).card=n := by
  classical
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans size)).symm
  let h := e.toEmbedding.trans (Function.Embedding.subtype (·∈X))
  have iff (v : V ↪ W) : (∀ x∈X,v x=u x) ↔ ∀ i,v (h i)=(h.trans u) i := by
    refine ⟨fun all i ↦ all _ (e i).property,?_⟩
    intro all x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have v' : h i=x := congrArg Subtype.val hi
    exact v' ▸ all i
  exact (congrArg card (filter_congr fun v _ ↦ iff v)).trans (hD h (h.trans u))

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.uniformFrames
#print axioms Erdos722.CircleAgreementSets.prepend
#print axioms Erdos722.CircleAgreementSets.prepend_agree
#print axioms Erdos722.CircleAgreementSets.descend_frames
#print axioms Erdos722.CircleAgreementSets.frames_on_set
