import Mathlib

/-! Counting simultaneous unit conditions for a seed and its translate. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset
open scoped Classical
noncomputable section

def sifted (M c : ℕ) : Finset ℕ := (range M).filter fun a => a.Coprime M ∧ (a+c).Coprime M

def combine {M N : ℕ} (co : M.Coprime N) (S T : Finset ℕ) : Finset ℕ :=
  (S ×ˢ T).image (fun v => (Nat.chineseRemainder co v.1 v.2).val)

theorem combine_card {M N : ℕ} (co : M.Coprime N) {S T : Finset ℕ}
    (sm : S⊆range M) (tn : T⊆range N) : (combine co S T).card=S.card*T.card := by
  rw [combine,←card_product]
  apply card_image_of_injOn
  rintro ⟨a,b⟩ ab ⟨u,v⟩ uv eq
  obtain ⟨ha,hb⟩ := mem_product.mp ab
  obtain ⟨hu,hv⟩ := mem_product.mp uv
  have h₁ := (Nat.chineseRemainder co a b).property
  have h₂ := (Nat.chineseRemainder co u v).property
  change (Nat.chineseRemainder co a b).val=(Nat.chineseRemainder co u v).val at eq
  rw [eq] at h₁
  exact Prod.ext ((h₁.1.symm.trans h₂.1).eq_of_lt_of_lt (mem_range.mp (sm ha)) (mem_range.mp (sm hu)))
    ((h₁.2.symm.trans h₂.2).eq_of_lt_of_lt (mem_range.mp (tn hb)) (mem_range.mp (tn hv)))

theorem combine_bounds {M N : ℕ} (mp : 0<M) (np : 0<N) (co : M.Coprime N) {S T : Finset ℕ}
    {v : ℕ} (mem : v∈combine co S T) :
    v<M*N ∧ ∃ a∈S, ∃ b∈T, v ≡ a [MOD M] ∧ v ≡ b [MOD N] := by
  obtain ⟨⟨a,b⟩,hit,rfl⟩ := mem_image.mp mem
  exact ⟨Nat.chineseRemainder_lt_mul co a b mp.ne' np.ne', a,(mem_product.mp hit).1,b,
    (mem_product.mp hit).2,(Nat.chineseRemainder co a b).property⟩

theorem sifted_product {M N : ℕ} (mp : 0<M) (np : 0<N) (co : M.Coprime N) (c : ℕ) :
    (sifted M c).card*(sifted N c).card ≤ (sifted (M*N) c).card := by
  rw [←combine_card co (S:=sifted M c) (T:=sifted N c) (filter_subset ..) (filter_subset ..)]
  apply card_le_card
  intro v h
  obtain ⟨lt,a,ha,b,hb,e,f⟩ := combine_bounds mp np co h
  obtain ⟨am,ac⟩ := (mem_filter.mp ha).2
  obtain ⟨bn,bc⟩ := (mem_filter.mp hb).2
  exact mem_filter.mpr ⟨mem_range.mpr lt,Nat.coprime_mul_iff_right.mpr
    ⟨e.gcd_eq.trans am,f.gcd_eq.trans bn⟩,Nat.coprime_mul_iff_right.mpr
    ⟨(e.add_right c).gcd_eq.trans ac,(f.add_right c).gcd_eq.trans bc⟩⟩

theorem sifted_prime (q c : ℕ) (pr : q.Prime) : q-2≤(sifted q c).card := by
  let _ : NeZero q := ⟨pr.ne_zero⟩
  let b := (-(c:ZMod q)).val
  have h (a : ℕ) (lt : a<q) (ne : a≠b) : ¬q∣a+c := by
    intro dv
    apply ne
    have z := (ZMod.natCast_eq_zero_iff (a+c) q).mpr dv
    rw [Nat.cast_add,←eq_neg_iff_add_eq_zero] at z
    simpa [b,ZMod.val_natCast,Nat.mod_eq_of_lt lt] using congrArg ZMod.val z
  have cover : range q ⊆ sifted q c ∪ {0,b} := by
    intro a ha
    by_cases one : a=0
    · simp [one]
    by_cases two : a=b
    · simp [two]
    exact mem_union_left _ (mem_filter.mpr ⟨ha,(pr.coprime_iff_not_dvd.mpr
      (fun dv => (Nat.le_of_dvd (Nat.pos_of_ne_zero one) dv).not_gt (mem_range.mp ha))).symm,
      (pr.coprime_iff_not_dvd.mpr (h a (mem_range.mp ha) two)).symm⟩)
  have ub := (card_le_card cover).trans (card_union_le ..)
  have pair : (insert 0 {b} : Finset ℕ).card≤2 := by simpa using card_insert_le 0 {b}
  rw [card_range] at ub
  omega

#print axioms combine_card
#print axioms sifted_product
#print axioms sifted_prime
end
end Arxiv.«2211.10788».PrimeGcdAtoms
