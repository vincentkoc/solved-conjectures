import CarmichaelTotientAggregateModulus

/-! # Many other preimages of the same totient in a translated interval -/

open Finset Real Filter
namespace CarmichaelTotient.LocalMultiplicities

open scoped Classical in
noncomputable def exceptions (a : ℝ) (A H : ℕ) : Finset ℕ :=
  (interval A H).filter (fun n ↦ (((partners A H n).erase n).card:ℝ) < (log H)^a)

theorem exceptions_subset (a : ℝ) (A H : ℕ) :
    exceptions a A H ⊆ rareInputs A H (⌈(log (H:ℝ))^a⌉₊+1) := by
  intro n hn
  obtain ⟨mem,few⟩ := mem_filter.mp hn
  have self : n ∈ partners A H n := mem_filter.mpr ⟨mem,rfl⟩
  have lt : ((partners A H n).erase n).card < ⌈(log (H:ℝ))^a⌉₊ := by
    exact_mod_cast (lt_of_lt_of_le few (Nat.le_ceil _))
  exact mem_filter.mpr ⟨mem,by have := card_erase_add_one self; omega⟩

private theorem remaining_slots {a c : ℝ} (an : 0 ≤ a) (cn : 0 ≤ c)
    {A H D : ℕ} (logH : 1 ≤ log (H:ℝ)) (shift : (A:ℝ) ≤ H*(log H)^c)
    (size : (log (H:ℝ))^(a+c+1) ≤ D) :
    (((A+H)/D:ℕ):ℝ)*(⌈(log (H:ℝ))^a⌉₊+1:ℕ)*log (log H) ≤ 6*H := by
  let L := log (H:ℝ)
  let x := L^a
  let y := L^c
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one logH
  have xp : 1 ≤ x := one_le_rpow logH an
  have yp : 1 ≤ y := one_le_rpow logH cn
  have dp : 0 < (D:ℝ) := (rpow_pos_of_pos lp _).trans_le size
  have prod : x*y*L ≤ D := by
    simpa only [L,x,y,rpow_add lp,rpow_one] using size
  have u : 0 ≤ log L := log_nonneg logH
  have uv : log L ≤ L := by linarith only [log_le_sub_one_of_pos lp]
  have k : ((⌈x⌉₊+1:ℕ):ℝ) ≤ 3*x := by
    have small := Nat.ceil_lt_add_one (zero_le_one.trans xp)
    push_cast
    linarith
  have ad : ((A:ℝ)+H) ≤ 2*H*y := by
    change (A:ℝ) ≤ H*y at shift
    nlinarith only [shift,mul_le_mul_of_nonneg_left yp (Nat.cast_nonneg (α:=ℝ) H)]
  have ratio : (((A+H)/D:ℕ):ℝ) ≤ ((A:ℝ)+H)/D := by simpa only [Nat.cast_add] using
    (Nat.cast_div_le (α:=ℝ) (m:=A+H) (n:=D))
  change (((A+H)/D:ℕ):ℝ)*(⌈x⌉₊+1:ℕ)*log L ≤ _
  calc
    _ ≤ (((A:ℝ)+H)/D)*(3*x)*L := by gcongr
    _ = (((A:ℝ)+H)*(3*x)*L)/D := by ring
    _ ≤ 6*H := by
      apply (div_le_iff₀ dp).mpr
      calc
        _ ≤ (2*H*y)*(3*x)*L := by gcongr
        _ = (6*H)*(x*y*L) := by ring
        _ ≤ _ := by gcongr

theorem translated_loss {a c : ℝ} (an : 0 ≤ a) (cn : 0 ≤ c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℕ, (A:ℝ) ≤ H*(log H)^c →
      ((exceptions a A H).card:ℝ)*log (log H) ≤ B*H := by
  obtain ⟨T,pr,large⟩ := large_modulus (a+c+1)
  let total := ∑ p ∈ T, 104*(p:ℝ)
  have tn : 0 ≤ total := by dsimp [total]; positivity
  refine ⟨total+6,by linarith,?_⟩
  filter_upwards [large,combined_loss T pr,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with H big loss logH A shift
  change 1 ≤ log (H:ℝ) at logH
  let D := modulus T (level · H)
  let K := ⌈(log (H:ℝ))^a⌉₊+1
  have comb := (card_le_card (exceptions_subset a A H)).trans (exceptional_bound A H K D)
  have count : ((exceptions a A H).card:ℝ) ≤ (missing D A H).card + (((A+H)/D:ℕ):ℝ)*K := by
    exact_mod_cast comb
  have first := loss A
  have last := remaining_slots an cn logH shift big
  change ((missing D A H).card:ℝ)*log (log H) ≤ total*H at first
  change (((A+H)/D:ℕ):ℝ)*K*log (log H) ≤ 6*H at last
  have b := mul_le_mul_of_nonneg_right count (log_nonneg logH)
  linarith only [b,first,last]

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.exceptions_subset
#print axioms CarmichaelTotient.LocalMultiplicities.translated_loss
