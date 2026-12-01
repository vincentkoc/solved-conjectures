import Erdos478LegendreWordInversion

/-! Uniform frequencies for all prescribed signs on a fixed set of
offsets, first on the prime cycle and then on the literal index interval. -/
namespace Erdos478.FactorialSignWords
open Finset
open scoped BigOperators Classical

theorem cyclic_discrepancy (S : Finset ℕ) (H : ℕ) : ∃ N : ℕ,∀ (p : ℕ) [Fact p.Prime],N≤p →
    ∀ e : ℕ → ℤ,(∀ i∈S,e i=1 ∨ e i= -1) →
      (H:ℤ)*|(2:ℤ)^S.card*signCount p S e-p|≤p := by
  classical
  let B := S.powerset.erase ∅
  let Q := 2^S.card*H
  have ex (U : Finset ℕ) (hu : U∈B) := word_cancellation U (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hu)) Q
  let cutoff := fun U ↦ if h : U∈B then (ex U h).choose else 0
  refine ⟨B.sup cutoff,fun p inst hp e signs ↦ fourier_error p S e signs H (fun U sub ne ↦ ?_)⟩
  have hu : U∈B := mem_erase.mpr ⟨ne.ne_empty,mem_powerset.mpr sub⟩
  have low : (ex U hu).choose≤p := (show (ex U hu).choose=cutoff U by simp [cutoff,hu]) ▸ (le_sup (f:=cutoff) hu).trans hp
  simpa only [Q,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (ex U hu).choose_spec p low

noncomputable def starts (p K : ℕ) [Fact p.Prime] (S : Finset ℕ) (e : ℕ → ℤ) :=
  (Ico 1 (p-K)).filter (fun n ↦ ∀ i∈S,facSign p (n+i)=e i)

theorem literal_count_error (p K : ℕ) [Fact p.Prime] (S : Finset ℕ) (height : ∀ i∈S,i≤K) (e : ℕ → ℤ) :
    (starts p K S e).card≤signCount p S e ∧ signCount p S e≤(starts p K S e).card+(K+1) := by
  classical
  let good := univ.filter (matchesWord p S e)
  let B := good.filter (fun x ↦ 1≤x.val ∧ x.val+K<p)
  have cast (x : ZMod p) (bound : x.val+K<p) (i : ℕ) (hi : i∈S) :
      (x+i).val=x.val+i := by
    have lt : x.val+i<p := by have := height i hi;omega
    calc
      _ = ((x.val:ZMod p)+(i:ZMod p)).val := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [←Nat.cast_add,ZMod.val_natCast_of_lt lt]
  have exactB : B.image ZMod.val=starts p K S e := by
    ext n
    constructor
    · rintro hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      obtain ⟨hg,lo,ub⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,fun i hi ↦ ?_⟩
      have atx := (mem_filter.mp hg).2 i hi
      rwa [cast x ub i hi] at atx
    · intro hn
      obtain ⟨range,all⟩ := mem_filter.mp hn
      obtain ⟨lo,up⟩ := mem_Ico.mp range
      have lt : n<p := by omega
      have nv : (n:ZMod p).val=n := ZMod.val_natCast_of_lt lt
      have bound : (n:ZMod p).val+K<p := by omega
      apply mem_image.mpr
      refine ⟨n,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i hi ↦ ?_⟩,by omega,bound⟩,nv⟩
      rw [cast _ bound i hi,nv]
      exact all i hi
  have size : B.card=(starts p K S e).card := by rw [←exactB,card_image_of_injective _ (ZMod.val_injective p)]
  let bad := univ.filter (fun x : ZMod p ↦ p≤x.val+K)
  have cover : good⊆B∪(bad∪{0}) := by
    intro x hx
    by_cases up : p≤x.val+K
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,up⟩))
    by_cases zero : x=0
    · exact mem_union_right _ (mem_union_right _ (mem_singleton.mpr zero))
    · have nonzero : x.val≠0 := fun eq ↦ zero (ZMod.val_injective p (eq.trans ZMod.val_zero.symm))
      exact mem_union_left _ (mem_filter.mpr ⟨hx,by omega,by omega⟩)
  have cap := (card_le_card cover).trans (card_union_le ..)
  have both := card_union_le bad ({0} : Finset (ZMod p))
  have ub : bad.card≤K := upper_boundary p K
  rw [card_singleton] at both
  change _≤good.card ∧ good.card≤_
  exact ⟨size ▸ card_le_card (filter_subset ..),by omega⟩

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.cyclic_discrepancy
#print axioms Erdos478.FactorialSignWords.starts
#print axioms Erdos478.FactorialSignWords.literal_count_error
