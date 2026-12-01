import Green51CubicVerticalRank
import Green51MixedCubicDichotomy

/-! # Classification of the admissible degree and trace ranks at the threshold -/

open scoped Pointwise

open Finset Green51FibreGraphs Green51CubicOmissions
open scoped Classical

namespace Green51CubicRigidity

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {I J : Type*} [Fintype I] [Fintype J]

theorem vertical_pos (u b a : I → K) (non : ∀ i,u i≠0) (i : I) :
    1 ≤ Module.finrank F (vertical (phases u b a)).range := by
  apply Submodule.one_le_finrank_iff.mpr
  intro bot
  obtain ⟨v,ok⟩ := Algebra.trace_surjective F K 1
  let V := vertical (phases u b a)
  have mem : V (u i*v) ∈ V.range := ⟨_,rfl⟩
  change V.range=⊥ at bot
  rw [bot] at mem
  have zero : V (u i*v)=0 := mem
  have actual : V (u i*v) i=1 := by
    change Algebra.trace F K (((u i*v)+b i*0+a i*0^2)/u i)=1
    simpa [non i] using ok
  exact zero_ne_one ((congrFun zero i).symm.trans actual)

theorem classify_counts (u b a z : I → K) (d e : J → K) (non : ∀ i,u i≠0)
    (odd : Algebra.trace F K 1=1) {m : ℕ} (dim : Module.finrank F K=m) (big : 2 ≤ m)
    (budget : Fintype.card I+Fintype.card J ≤ m+1) (cover : mixed_cover u b a z d e) :
    (Fintype.card J=0 ∧ ∀ i j,u i=u j) ∨
    (Fintype.card J=1 ∧ Fintype.card I=m ∧ Function.Surjective (vertical (phases u b a))) := by
  classical
  let L := phases u b a
  let V := vertical L
  have cod : Module.finrank F (I → F)=Fintype.card I := by simp
  have rank : Module.finrank F V.range ≤ Fintype.card I := cod ▸ Submodule.finrank_le V.range
  have kr := V.finrank_range_add_finrank_ker
  rw [dim] at kr
  have sur (h : Module.finrank F V.range=Fintype.card I) : Function.Surjective V :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans cod.symm))
  by_cases has : ∃ s t : K,s≠0 ∧ L (s,t)=0
  · obtain ⟨s,t,ns,hit⟩ := has
    have pay := fibre_budget u b a z d e non odd cover s t ns hit
    change 2^(Module.finrank F V.ker) ≤ Fintype.card J at pay
    rw [show Module.finrank F V.ker=m-Module.finrank F V.range by omega] at pay
    rcases possible_slots budget rank pay with ⟨one,rv,pi⟩|⟨two,rv,pi⟩
    · exact Or.inr ⟨one,pi,sur (rv.trans pi.symm)⟩
    · have kpos : 1 ≤ Module.finrank F V.ker := by omega
      obtain ⟨c,hc,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp kpos)
      let g : Fin 2 ≃ J := (Fintype.equivFinOfCardEq two).symm
      have conv : mixed_cover u b a z (fun i => d (g i)) (fun i => e (g i)) := by
        intro h hn v
        rcases cover h hn v with yes|⟨j,eq⟩
        · exact Or.inl yes
        · exact Or.inr ⟨g.symm j,by simpa using eq⟩
      have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),dim,ZMod.card]
      have sz : 3 ≤ Fintype.card K := by rw [card];have b := Nat.pow_le_pow_right (show 0 < 2 by decide) big;omega
      exact (exclude_two u b a z _ _ non odd sz (sur (rv.trans pi.symm)) c nc hc conv).elim
  · have em : missed (fun i => cubic (u i) (b i) (a i) (z i))=∅ := by
      apply card_eq_zero.mp
      rw [missed_coordinates u b a z non odd]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨s,t⟩ mem
      simp only [mem_filter,mem_univ,true_and] at mem
      exact has ⟨s,t,mem⟩
    have formula := (full_iff u b a z non odd).mp em
    change Module.finrank F L.range=Module.finrank F K+Module.finrank F V.range at formula
    rw [dim] at formula
    have upper := Submodule.finrank_le L.range
    rw [cod] at upper
    have pi : 0 < Fintype.card I := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp pi
    have positive : 1 ≤ Module.finrank F V.range := vertical_pos u b a non i
    have vrank : Module.finrank F V.range ≤ 1 := by omega
    exact Or.inl ⟨by omega,common_leading u b a non vrank⟩

theorem single_exact (u b a z : I → K) (d e : K) (non : ∀ i,u i≠0)
    (odd : Algebra.trace F K 1=1) (bij : Function.Bijective (vertical (phases u b a))) :
    mixed_cover u b a z (fun _ : Unit => d) (fun _ => e) ↔
      ∀ s : K,phases u b a (s,d*s+e*s^2)=0 := by
  classical
  let L := phases u b a
  let V := vertical L
  constructor
  · intro covers s
    by_cases ns : s=0
    · subst s
      simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero]
      exact map_zero L
    obtain ⟨t,hit⟩ := active_everywhere L bij.surjective s
    obtain ⟨_,eq⟩ := companion_phase u b a z _ _ non odd covers s t ns hit
    change t=d*s+e*s^2 at eq
    rw [←eq];exact hit
  · intro follows h nh v
    by_cases yes : ∃ i x,cubic (u i) (b i) (a i) (z i) x+cubic (u i) (b i) (a i) (z i) (x+h)=v
    · exact Or.inl yes
    let s := h⁻¹
    let t := v/h^3
    have active : L (s,t)=0 := by
      funext i
      have bit : ∀ w : F,w≠1 → w=0 := by decide
      apply bit;intro one
      exact yes ⟨i,(trace_hit_iff (u i) (b i) (a i) (z i) h v (non i) nh odd).mpr one⟩
    have lin (w : K) : L (s,w)=L (s,0)+V w := by
      calc L (s,w)=L ((s,0)+(0,w)) := by simp
           _ = _ := map_add _ _ _
    have cand : L (s,d*s+e*s^2)=0 := follows s
    have eq := active.trans cand.symm
    rw [lin t,lin (d*s+e*s^2)] at eq
    have value := bij.injective (add_left_cancel eq)
    change v/h^3=d*h⁻¹+e*(h⁻¹)^2 at value
    refine Or.inr ⟨(),?_⟩
    field_simp [nh] at value
    linear_combination -value

end Green51CubicRigidity

#print axioms Green51CubicRigidity.vertical_pos
#print axioms Green51CubicRigidity.classify_counts
#print axioms Green51CubicRigidity.single_exact
