import Green51OrderingFiniteSamples
import Mathlib.Data.Nat.Choose.Bounds

/-! # Comparing a uniform slice with independent ordered draws -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset
open scoped Classical

theorem fraction_gap {a A b B w : ℝ} (hA : 0<A) (hB : 0<B) (ha : 0≤a) (aA : a≤A)
    (total : A*w≤B) (low : a*w≤b) (high : (A-a)*w≤B-b) :
    |a/A-b/B|≤1-A*w/B := by
  rw [abs_le]
  constructor <;> field_simp
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr total),
      mul_nonneg hA.le (sub_nonneg.mpr high)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr aA) (sub_nonneg.mpr total),
      mul_nonneg hA.le (sub_nonneg.mpr low)]

theorem ordering_gap {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (T : Finset α) (k : ℕ) (cap : k≤T.card) (P : Finset α → Prop) :
    let C := T.powersetCard k
    let B := (Fintype.card α : ℝ)^k
    |((C.filter P).card:ℝ)/C.card-
      ((univ.filter (fun v : Fin k → α => P (support v))).card:ℝ)/B|≤
      1-((C.card:ℝ)*k.factorial)/B := by
  classical
  intro C B
  let U := (univ : Finset (Fin k → α))
  let pass := fun v : Fin k → α => P (support v)
  have size : ∀ s∈C,s.card=k := fun _ h => (mem_powersetCard.mp h).2
  have lift (Q : Finset α → Prop) :
      (C.filter Q).card*k.factorial≤(U.filter (fun v => Q (support v))).card := by
    rw [← count_orderings (C.filter Q) (fun _ h => size _ (mem_filter.mp h).1)]
    exact card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp h).2).2⟩)
  have low := lift P
  have alt := lift (fun s => ¬P s)
  have sC := card_filter_add_card_filter_not (s:=C) P
  have sU := card_filter_add_card_filter_not (s:=U) pass
  have cardB : (U.card:ℝ)=B := by simp [U,B,Fintype.card_fun]
  change |_-(↑(U.filter pass).card:ℝ)/B|≤_
  rw [← cardB]
  apply fraction_gap
  · exact_mod_cast (show 0<C.card by rw [show C=T.powersetCard k from rfl,card_powersetCard];exact Nat.choose_pos cap)
  · rw [cardB]
    exact pow_pos (by exact_mod_cast Fintype.card_pos) _
  · positivity
  · exact_mod_cast card_le_card (filter_subset P C)
  · have bound : C.card*k.factorial≤U.card := by
      rw [← count_orderings C size]
      exact card_le_card (filter_subset _ _)
    exact_mod_cast bound
  · exact_mod_cast low
  · have h₁ : ((C.filter P).card:ℝ)+(C.filter (fun s => ¬P s)).card=C.card := by exact_mod_cast sC
    have h₂ : ((U.filter pass).card:ℝ)+(U.filter (fun v => ¬pass v)).card=U.card := by exact_mod_cast sU
    have h₃ : ((C.filter (fun s => ¬P s)).card:ℝ)*k.factorial≤(U.filter (fun v => ¬pass v)).card := by
      have lifted := (Nat.cast_le (α:=ℝ)).mpr alt
      push_cast at lifted
      convert lifted using 1 <;> congr 2
      · apply congrArg Finset.card
        ext z; simp
      · ext z; simp [pass]
    rw [← h₁,← h₂]
    simpa using h₃

theorem clean_loss {m k : ℕ} (cap : k≤ m) :
    1-(((m.choose k:ℕ):ℝ)*k.factorial)/((m:ℝ)+1)^k≤(k:ℝ)^2/(m+1:ℕ) := by
  let N : ℝ := (m:ℝ)+1
  have pos : 0<N := by dsimp [N];positivity
  have small : (k:ℝ)≤N := by dsimp [N];exact_mod_cast (show k≤ m+1 by omega)
  have a : (N-k)^k≤((m.descFactorial k:ℕ):ℝ) := by
    have h := m.pow_sub_le_descFactorial k
    have h' : (((m+1-k:ℕ):ℝ)^k)≤((m.descFactorial k:ℕ):ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_sub (by omega : k≤ m+1),Nat.cast_add,Nat.cast_one,N] using h'
  have b := one_add_mul_le_pow (a:= -((k:ℝ)/N)) (by nlinarith [(div_le_one pos).mpr small]) k
  have id : 1+ -((k:ℝ)/N)=(N-k)/N := by field_simp; ring
  rw [id,div_pow] at b
  rw [mul_comm,← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose]
  change 1-_/N^k≤(k:ℝ)^2/((m+1:ℕ):ℝ)
  rw [show ((m+1:ℕ):ℝ)=N by simp [N]]
  have c := (div_le_div_iff_of_pos_right (pow_pos pos k)).mpr a
  nlinarith [show (k:ℝ)^2/N=(k:ℝ)*(k/N) by ring]

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.fraction_gap
#print axioms Green51ConditionalPlaneRanks.ordering_gap
#print axioms Green51ConditionalPlaneRanks.clean_loss
