import EmirpOrientationDigits
import EmirpPrimeBlockCounts

/-! Opposite decimal windows obstruct a global relative density of orientation. -/
namespace Emirp.Orientation

open Finset Filter Real
open scoped Topology

def smaller (n : ℕ) : Prop := reverse10 n<n

private theorem block_mono {P Q : ℕ → Prop} {a b : ℕ}
    (imp : ∀ n∈Ico a b, n.Prime → P n → Q n) : block P a b ≤ block Q a b := by
  classical
  apply card_le_card
  intro n hn
  obtain ⟨hw,prime,hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hw,prime,imp n hw prime hp⟩

private theorem block_cover {P Q R : ℕ → Prop} {a b : ℕ}
    (imp : ∀ n∈Ico a b,n.Prime → P n → Q n ∨ R n) :
    block P a b ≤ block Q a b+block R a b := by
  classical
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n hn
  obtain ⟨hw,prime,hp⟩ := mem_filter.mp hn
  rcases imp n hw prime hp with l|r
  · exact mem_union_left _ (mem_filter.mpr ⟨hw,prime,l⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hw,prime,r⟩)

private theorem low_count (k : ℕ) (big : 2<10^k) :
    block smaller (10^k) (2*10^k) ≤ block (fun n => n%10=1) (10^k) (2*10^k) := by
  classical
  apply block_mono
  intro n window prime order
  obtain ⟨lo,hi⟩ := mem_Ico.mp window
  have one := low_window lo hi order
  have nz : n%10≠0 := by
    intro zero
    have div : 2∣n := dvd_trans (by decide : 2∣10) (Nat.dvd_of_mod_eq_zero zero)
    exact (big.trans_le lo).ne ((Nat.dvd_prime prime).mp div |>.resolve_left (by decide))
  omega

private theorem high_count (k : ℕ) :
    block (fun _ => True) (9*10^k) (10*10^k) ≤
      block smaller (9*10^k) (10*10^k)+block (fun n => n%10=9) (9*10^k) (10*10^k) := by
  classical
  apply block_cover
  intro n window prime _
  obtain ⟨lo,hi⟩ := mem_Ico.mp window
  by_cases last : n%10=9
  · exact Or.inr last
  · have cap : n < 10^(k+1) := by simpa only [pow_succ'] using hi
    exact Or.inl (high_window lo cap (by omega))

theorem orientation_not_asymptotic (ap : ProgressionCounts) (c : ℝ) : ¬asymptotic smaller c := by
  intro hyp
  have first : asymptotic (fun n => n%10=1) (1/4) := by
    simpa only [show Nat.totient 10=4 by decide,Nat.cast_ofNat] using ap 10 1 (by decide) (by decide) (by decide)
  have last : asymptotic (fun n => n%10=9) (1/4) := by
    simpa only [show Nat.totient 10=4 by decide,Nat.cast_ofNat] using ap 10 9 (by decide) (by decide) (by decide)
  have allP : asymptotic (fun _ => True) 1 := by
    have u : (fun n : ℕ => n%1=0)=(fun _ => True) := by
      funext n
      exact propext ⟨fun _ => trivial,fun _ => Nat.mod_one n⟩
    have h := ap 1 0 (by decide) (by decide) (by decide)
    rw [u] at h
    norm_num at h
    exact h
  have grow : Tendsto (fun k : ℕ => 10^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10:ℕ))
  have low := (scaled_block hyp (a:=1) (b:=2) (by decide) (by decide)).comp grow
  have low1 := (scaled_block first (a:=1) (b:=2) (by decide) (by decide)).comp grow
  have top := (scaled_block allP (a:=9) (b:=10) (by decide) (by decide)).comp grow
  have high := (scaled_block hyp (a:=9) (b:=10) (by decide) (by decide)).comp grow
  have high9 := (scaled_block last (a:=9) (b:=10) (by decide) (by decide)).comp grow
  have small := le_of_tendsto_of_tendsto low low1 (by
    filter_upwards [grow.eventually_gt_atTop 2] with k h
    simp only [Function.comp_apply,one_mul]
    gcongr
    exact_mod_cast low_count k h)
  have large := le_of_tendsto_of_tendsto top (high.add high9) (by
    filter_upwards with k
    simp only [Function.comp_apply]
    rw [← add_div,← add_mul]
    gcongr
    exact_mod_cast high_count k)
  norm_num at small large
  linarith

#print axioms Emirp.Orientation.orientation_not_asymptotic

end Emirp.Orientation
