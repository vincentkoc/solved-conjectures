import Erdos722InterpolatingCircleCharts
import Erdos722TripleListCertificates

/-! Count interpolants of every ordered triple in arbitrary source and
target charts. This count transfers to unordered triples with arbitrary labels. -/
namespace Erdos722.CircleInterpolation
open Matrix OnePoint Finset SublinePencils SublineEmbeddings
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

noncomputable def fullMaps := univ.filter (fun u : OnePoint K ↪ OnePoint L ↦ ∀ B∈design E,B.map u∈design F)

theorem ordered_triple_count (ep : E≠⊤) (ec : 2<Fintype.card E) (h : Fin 3 ↪ OnePoint K) (j : Fin 3 ↪ OnePoint L) :
    ((fullMaps E F).filter (fun u ↦ ∀ i,u (h i)=j i)).card=
      if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0 := by
  classical
  let a := frameChart h
  let b := frameChart j
  let T := (fullMaps E F).filter (fun u ↦ ∀ i,u (h i)=j i)
  have mem (u : OnePoint K ↪ OnePoint L) : u∈T ↔ interpolates E F a b ∅ (fun _ ↦ 0) u := by
    simp only [T,fullMaps,mem_filter,mem_univ,true_and,interpolates,fitsFrame,a,b,frameChart_apply,
      notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
  have num : T.card=Nat.card {u : OnePoint K ↪ OnePoint L // interpolates E F a b ∅ (fun _ ↦ 0) u} := by
    rw [←Nat.card_congr (Equiv.subtypeEquivRight mem),Nat.card_eq_fintype_card,Fintype.card_coe]
  by_cases eq : Nat.card E=Nat.card F
  · rw [if_pos eq,←show T.card=((fullMaps E F).filter (fun u ↦ ∀ i,u (h i)=j i)).card from rfl,num,
      ←Nat.card_congr (dataEquiv E F ep ec eq a b ∅ (fun _ ↦ 0))]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ h ↦ (notMem_empty _ h).elim)
  · rw [if_neg eq]
    have := value_mismatch E F ep ec eq a b ∅ (fun _ ↦ 0)
    exact num.trans Nat.card_of_isEmpty

theorem triple_readout_count (ep : E≠⊤) (ec : 2<Fintype.card E) (X : Finset (OnePoint K)) (size : X.card=3)
    (w : OnePoint K → OnePoint L) :
    ((fullMaps E F).filter (fun u ↦ ∀ x∈X,u x=w x)).card=
      if Nat.card E=Nat.card F ∧ Set.InjOn w (X:Set (OnePoint K)) then Nat.card (K →+* L) else 0 := by
  classical
  by_cases inj : Set.InjOn w (X:Set (OnePoint K))
  · let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans size)).symm
    let h := e.toEmbedding.trans (Function.Embedding.subtype (·∈X))
    let j : Fin 3 ↪ OnePoint L := ⟨fun i ↦ w (h i),fun i l eq ↦ h.injective (inj (e i).property (e l).property eq)⟩
    have iff (u : OnePoint K ↪ OnePoint L) : (∀ x∈X,u x=w x) ↔ ∀ i,u (h i)=j i := by
      refine ⟨fun all i ↦ all (h i) (e i).property,?_⟩
      intro all x hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      have v : h i=x := congrArg Subtype.val hi
      exact v ▸ all i
    simp only [inj,and_true]
    exact (congrArg card (filter_congr fun u _ ↦ iff u)).trans (ordered_triple_count E F ep ec h j)
  · rw [if_neg (fun hh ↦ inj hh.2),card_eq_zero,eq_empty_iff_forall_notMem]
    intro u hu
    have eq := (mem_filter.mp hu).2
    exact inj (fun x hx y hy same ↦ u.injective ((eq x hx).trans (same.trans (eq y hy).symm)))

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.fullMaps
#print axioms Erdos722.CircleInterpolation.ordered_triple_count
#print axioms Erdos722.CircleInterpolation.triple_readout_count
