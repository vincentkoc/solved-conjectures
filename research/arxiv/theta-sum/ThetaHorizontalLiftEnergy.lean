import ThetaHorizontalFourthMoment

/-! Passing from exact additive energy to cyclic energy loses at most the number of lifts. -/
namespace Arxiv.«2501.03234».ThetaHorizontalLiftEnergy
open Finset
noncomputable section
variable {α : Type*} {L : ℕ} [NeZero L]

def exactPairs (A : Finset α) (v : α → ℕ) :=
  (A ×ˢ A).filter fun ab => v ab.1=v ab.2
def fibre (A : Finset α) (v : α → ℕ) (z : ZMod L) :=
  A.filter fun a => (v a:ZMod L)=z
def part (A : Finset α) (v : α → ℕ) (z : ZMod L) (q : ℕ) :=
  (fibre A v z).filter fun a => v a/L=q

theorem all_parts {A : Finset α} {v : α → ℕ} {K : ℕ} (hK : ∀ x∈A,v x/L<K) :
    (∑ z : ZMod L,∑ q∈range K,(part A v z q).card^2)=(exactPairs A v).card := by
  let E := exactPairs A v
  let f (ab : α×α) := ((v ab.1:ZMod L),v ab.1/L)
  have maps (ab : α×α) (hab : ab∈E) : f ab∈(univ:Finset (ZMod L)) ×ˢ range K :=
    mem_product.mpr ⟨mem_univ _,mem_range.mpr (hK _ (mem_product.mp (mem_filter.mp hab).1).1)⟩
  have H := card_eq_sum_card_fiberwise maps
  rw [sum_product] at H
  rw [H]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro q _
  rw [pow_two,←card_product]
  congr 1
  ext ab
  simp only [part,fibre,E,exactPairs,f,mem_product,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨ha,haz⟩,haq⟩,⟨⟨hb,hbz⟩,hbq⟩⟩
    have he : v ab.1%L=v ab.2%L := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val (haz.trans hbz.symm)
    have hh := Nat.mod_add_div (v ab.1) L
    rw [he,haq,←hbq,Nat.mod_add_div] at hh
    exact ⟨⟨⟨ha,hb⟩,hh.symm⟩,haz,haq⟩
  · rintro ⟨⟨⟨ha,hb⟩,he⟩,hz,hq⟩
    exact ⟨⟨⟨ha,hz⟩,hq⟩,⟨⟨hb,he ▸ hz⟩,he ▸ hq⟩⟩

theorem cyclic_le {A : Finset α} {v : α → ℕ} {K : ℕ} (hK : ∀ x∈A,v x/L<K) :
    (∑ z : ZMod L,(fibre A v z).card^2)≤K*(exactPairs A v).card := by
  rw [←all_parts hK,mul_sum]
  apply sum_le_sum
  intro z _
  have H := card_eq_sum_card_fiberwise (s:=fibre A v z) (t:=range K) (f:=fun a => v a/L)
    (fun a ha => mem_range.mpr (hK a (mem_filter.mp ha).1))
  rw [H]
  simpa only [part,one_mul,one_pow,sum_const,card_range,smul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq (range K) (fun _ => (1:ℕ)) (fun q => (part A v z q).card)

#print axioms all_parts
#print axioms cyclic_le
end
end Arxiv.«2501.03234».ThetaHorizontalLiftEnergy
