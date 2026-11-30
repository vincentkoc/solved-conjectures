import HosoyaCoindexPairFieldHeight
import HosoyaOddDicksonRootCoordinates
import Mathlib.LinearAlgebra.Lagrange

/-! Distinct rational roots in the residue characteristic distinguish all source coordinates. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open Polynomial Finset OddHosoyaAction DicksonModels DicksonDivisors NumberField
open scoped NumberField
noncomputable section

private theorem polynomial_from_nodes {R I : Type*} [CommRing R] [IsDomain R] [Fintype I]
    {P : R[X]} (mon : P.Monic) (deg : P.natDegree=Fintype.card I)
    (r : I → R) (inj : Function.Injective r) (zero : ∀ i,P.eval (r i)=0) :
    P=∏ i : I,(X-C (r i)) := by
  classical
  let G : R[X] := ∏ i : I,(X-C (r i))
  have gm : G.Monic := monic_prod_X_sub_C r univ
  have gd : G.natDegree=Fintype.card I := by simp [G]
  apply eq_of_degree_le_of_eval_index_eq univ inj.injOn
  · simp [degree_eq_natDegree mon.ne_zero,deg]
  · rw [degree_eq_natDegree mon.ne_zero,degree_eq_natDegree gm.ne_zero,deg,gd]
  · exact mon.leadingCoeff.trans gm.leadingCoeff.symm
  · intro i _
    rw [zero i,eval_prod]
    symm
    exact Finset.prod_eq_zero (mem_univ i) (by simp)

private theorem equal_images {I J F : Type*} [Fintype I] [Fintype J]
    (f : I → F) (g : J → F) (inj : Function.Injective g)
    (card : Fintype.card I=Fintype.card J) (cover : ∀ j,∃ i,f i=g j) :
    Function.Injective f ∧ ∀ i,∃ j,f i=g j := by
  classical
  have sub : univ.image g ⊆ univ.image f := by
    intro y hy
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    obtain ⟨i,e⟩:=cover j
    exact mem_image.mpr ⟨i,mem_univ _,e⟩
  have cg : (univ.image g).card=Fintype.card J := by rw [card_image_of_injective _ inj,card_univ]
  have cf : (univ.image f).card≤Fintype.card I := card_image_le.trans_eq card_univ
  have same := eq_of_subset_of_card_le sub (cf.trans_eq (card.trans cg.symm))
  refine ⟨?_,?_⟩
  · have eq : (univ.image f).card= (univ : Finset I).card :=  by rw [←same,cg,←card,card_univ]
    exact fun i j h => card_image_iff.mp eq (mem_univ i) (mem_univ j) h
  · intro i
    have mem : f i∈univ.image g := same ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨j,_,e⟩:=mem_image.mp mem
    exact ⟨j,e.symm⟩

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] (L : Layer K n)

theorem dickson_node (i : ZMod n) : D n (L.node false i)= -3 := by
  simpa only [model,Bool.false_eq_true,if_false,IsRoot.def,eval_sub,eval_C,sub_eq_zero,D]
    using L.node_root false i

def integralNode (i : ZMod n) : 𝓞 K :=
  ⟨L.node false i,source_root_integral (NeZero.pos n) (dickson_node L i)⟩

theorem source_product : model (𝓞 K) n false=∏ i : ZMod n,(X-C (integralNode L i)) := by
  apply polynomial_from_nodes (model_degree _ (NeZero.pos n) false).monic
    ((model_degree _ (NeZero.pos n) false).natDegree_eq.trans (ZMod.card n).symm) _
    (fun _ _ h => L.node_injective false (congrArg (fun x : 𝓞 K => (x:K)) h))
  intro i
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [map_zero,←eval_map_apply,model_map]
  exact L.node_root false i

theorem residue_coordinates {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ρ : 𝓞 K →+* F) (ι : ZMod p →+* F)
    (full : Nat.card {x : ZMod p // D n x= -3}=n) :
    Function.Injective (fun i => ρ (integralNode L i)) ∧
      ∀ i,∃ u : ZMod p,ρ (integralNode L i)=ι u := by
  classical
  let J := {x : ZMod p // D n x= -3}
  let g : J → F := fun x => ι x.val
  have eq : model F n false=∏ i : ZMod n,(X-C (ρ (integralNode L i))) := by
    have h := congrArg (Polynomial.map ρ) (source_product L)
    simpa only [model_map,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using h
  have cover (j : J) : ∃ i,ρ (integralNode L i)=g j := by
    have trace := (map_D ι n j.val).symm
    rw [j.property,map_neg,_root_.map_ofNat] at trace
    have hz : (model F n false).eval (g j)=0 := by
      simpa only [model,Bool.false_eq_true,if_false,eval_sub,eval_C,sub_eq_zero,D,g] using trace
    rw [eq,eval_prod] at hz
    obtain ⟨i,_,z⟩ := Finset.prod_eq_zero_iff.mp hz
    exact ⟨i,(sub_eq_zero.mp (by simpa using z : g j-ρ (integralNode L i)=0)).symm⟩
  obtain ⟨inj,all⟩ := equal_images _ g (ι.injective.comp Subtype.val_injective)
    (by rw [ZMod.card,←Nat.card_eq_fintype_card];exact full.symm) cover
  refine ⟨inj,?_⟩
  intro i
  obtain ⟨j,hj⟩ := all i
  exact ⟨j.val,hj⟩

#print axioms residue_coordinates
end
end Arxiv.«2211.10788».CoindexDiscriminants
