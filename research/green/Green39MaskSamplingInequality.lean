import Green39SparseWindowQuota

/-! # Selecting the interval origin and its direction after sampling -/

open Finset Green39SparseWindowQuota Green39DirectedGapMarks Green39IndependentSliceProbability
open Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39MaskSamplingInequality

def anyArc {p : ℕ} [NeZero p] (m b : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ (d z : ZMod p) (T : Finset (ZMod p)), d ≠ 0 ∧
    T ⊆ (progression d m).image (fun t => t+z) ∧ T.card ≤ b ∧ A+T=univ

theorem center {p m b : ℕ} [NeZero p] (A : Finset (ZMod p)) (h : anyArc m b A) :
    ∃ d : ZMod p, d ≠ 0 ∧ direction d m b A := by
  obtain ⟨d,z,T,ne,sub,card,full⟩ := h
  let U := T.image fun t => t-z
  refine ⟨d,ne,U,?_,card_image_le.trans card,?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hv,eq⟩ := mem_image.mp (sub ht)
    simpa only [←eq,add_sub_cancel_right] using hv
  · apply eq_univ_of_forall
    intro x
    have hx : x+z ∈ A+T := full ▸ mem_univ _
    obtain ⟨a,ha,t,ht,eq⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨a,ha,t-z,mem_image.mpr ⟨t,ht,rfl⟩,by linear_combination eq⟩

theorem permute {p m b k : ℕ} [Fact p.Prime] (d : ZMod p) (ne : d ≠ 0) :
    chance (direction d m b) k ≤ chance (direction (1:ZMod p) m b) k := by
  let e := Equiv.mulLeft₀ (d⁻¹) (inv_ne_zero ne)
  have move (A : Finset (ZMod p)) (h : direction d m b A) : direction 1 m b (A.image e) := by
    obtain ⟨T,sub,small,full⟩ := h
    refine ⟨T.image e,?_,card_image_le.trans small,eq_univ_of_forall fun x => ?_⟩
    · intro t ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hv)
      refine mem_image.mpr ⟨i,hi,?_⟩
      change 1*(i:ZMod p)=d⁻¹*(d*(i:ZMod p))
      rw [←mul_assoc,inv_mul_cancel₀ ne]
    · have pre : e.symm x ∈ A+T := full ▸ mem_univ _
      obtain ⟨a,ha,t,ht,eq⟩ := mem_add.mp pre
      refine mem_add.mpr ⟨e a,mem_image.mpr ⟨a,ha,rfl⟩,e t,mem_image.mpr ⟨t,ht,rfl⟩,?_⟩
      calc
        e a+e t = e (a+t) := (mul_add d⁻¹ a t).symm
        _ = x := eq ▸ e.apply_symm_apply x
  let P := good (direction d m b) k
  let Q := good (direction (1:ZMod p) m b) k
  have into : P.image (image e) ⊆ Q := by
    intro X hx
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    obtain ⟨hk,ok⟩ := mem_good.mp hA
    exact mem_good.mpr ⟨(card_image_of_injective _ e.injective).trans hk,move A ok⟩
  have cnt := card_le_card into
  rw [card_image_of_injective P (image_injective e.injective)] at cnt
  exact div_le_div_of_nonneg_right (by exact_mod_cast cnt) (Nat.cast_nonneg _)

theorem adaptive {p m b k : ℕ} [Fact p.Prime] :
    chance (anyArc (p:=p) m b) k ≤ (p:ℝ)*chance (direction (1:ZMod p) m b) k := by
  let D := (univ : Finset (ZMod p)).erase 0
  have into := Green39TypicalDifferenceSet.chance_mono (P:=anyArc (p:=p) m b)
    (Q:=fun A => ∃ d∈D,direction d m b A) k (by
      intro A h
      obtain ⟨d,ne,ok⟩ := center A h
      exact ⟨d,mem_erase.mpr ⟨ne,mem_univ _⟩,ok⟩)
  refine (into.trans (Green39CatalogueTails.chance_catalogue D _ k)).trans ?_
  have sum := sum_le_sum (s:=D) (fun d hd => permute (k:=k) (m:=m) (b:=b) d (mem_erase.mp hd).1)
  have count : D.card ≤ p := by simpa only [ZMod.card] using card_le_univ D
  simp only [sum_const,nsmul_eq_mul] at sum
  exact sum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by unfold chance;positivity))

#print axioms center
#print axioms permute
#print axioms adaptive

end Green39MaskSamplingInequality
