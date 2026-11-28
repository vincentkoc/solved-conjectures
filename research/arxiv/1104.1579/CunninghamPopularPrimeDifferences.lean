import CunninghamPopularGapLower
import CunninghamPopularGapCounts

/-! Positive proportions of differences with many prime representations. -/
namespace CunninghamChain.PopularGaps
open Finset Filter Real
open scoped Classical

/-- Indices i denote the positive gap i+1. Each representation is counted by
its smaller seed, with both endpoints in A. -/
noncomputable def popular (θ : ℝ) (A : Finset ℕ) (N H : ℕ) :=
  (range H).filter fun i => θ*N ≤ ((starts A (i+1)).card:ℝ)*(log N)^2

private lemma scaled_gap_sum {A : Finset ℕ} {N H : ℕ} {η : ℝ} (ep : 0<η)
    (np : 1<N) (short : H≤N) (size : η*N≤(A.card:ℝ)*log N)
    (length : 4*log N≤η*H) (inside : A⊆N.primesLE) :
    η^2*(H*N:ℝ) ≤ 8*(∑ i∈range H,((starts A (i+1)).card:ℝ))*(log N)^2 := by
  let L := log (N:ℝ)
  have lp : 0<L := log_pos (by exact_mod_cast np)
  have nr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<(H:ℝ) := by
    by_contra! no
    have eq : (H:ℝ)=0 := le_antisymm no (Nat.cast_nonneg _)
    change 4*L≤η*H at length
    rw [eq,mul_zero] at length
    linarith
  have many : 4*N≤H*A.card := by
    have bound : (4*(N:ℝ))*L ≤ (H*(A.card:ℝ))*L := calc
      _ = (4*L)*N := by ring
      _ ≤ (η*H)*N := mul_le_mul_of_nonneg_right length nr.le
      _ = H*(η*N) := by ring
      _ ≤ H*((A.card:ℝ)*L) := mul_le_mul_of_nonneg_left size hr.le
      _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_right bound lp)
  have fin := gap_sum_lower (fun a h => Nat.le_of_mem_primesLE (inside h)) short many
    (by exact_mod_cast hr)
  have ar : (H:ℝ)*(A.card:ℝ)^2 ≤ 8*N*(∑ i∈range H,((starts A (i+1)).card:ℝ)) := by exact_mod_cast fin
  apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ nr
  calc _ = H*(η*N)^2 := by ring
       _ ≤ H*((A.card:ℝ)*L)^2 := mul_le_mul_of_nonneg_left
         (pow_le_pow_left₀ (mul_nonneg ep.le nr.le) size _) hr.le
       _ = (H*(A.card:ℝ)^2)*L^2 := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right ar (sq_nonneg L)).trans_eq (by dsimp [L];ring)

private theorem fraction_of_root_bound {x h θ C : ℝ} (hn : 0<h) (xp : 0≤x)
    (xh : x≤h) (tp : 0<θ) (cp : 0<C) (bound : θ*h ≤ C*(x+sqrt (x*h))) :
    (θ/(2*C))^2*h ≤ x := by
  have r : x ≤ sqrt (x*h) := Real.le_sqrt_of_sq_le (by simpa only [pow_two] using mul_le_mul_of_nonneg_left xh xp)
  have low : θ/(2*C)*h ≤ sqrt (x*h) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [bound,mul_le_mul_of_nonneg_left r cp.le]
  have sq := pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤θ/(2*C)) hn.le) low 2
  rw [Real.sq_sqrt (mul_nonneg xp hn.le)] at sq
  apply le_of_mul_le_mul_right (a:=h) _ hn
  nlinarith only [sq]

/-- Uniformly for any set of at least ηN/log N primes up to N and every gap
cutoff between 4 log N/η and N, a positive proportion of the gaps each occur
at least η²N/(16 log²N) times. -/
theorem popular_prime_differences {η : ℝ} (ep : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ N : ℕ in atTop, ∀ (H : ℕ) (A : Finset ℕ), A⊆N.primesLE →
      η*N≤(A.card:ℝ)*log N → 4*log N≤η*H → H≤N →
      δ*H ≤ ((popular (η^2/16) A N H).card:ℝ) := by
  obtain ⟨C,cp,upper⟩ := sparse_prime_pairs
  let θ := η^2/16
  have tp : 0<θ := by dsimp [θ];positivity
  refine ⟨(θ/(2*C))^2,by positivity,?_⟩
  filter_upwards [upper,eventually_gt_atTop 1] with N up np
  intro H A inside size length short
  let U := popular θ A N H
  let F (i : ℕ) : ℝ := ((starts A (i+1)).card:ℝ)*(log N)^2
  have sub : U⊆range H := filter_subset ..
  have uc : (U.card:ℝ)≤H := by exact_mod_cast (card_le_card sub).trans_eq (card_range H)
  have lr := scaled_gap_sum ep np short size length inside
  have small : (∑ i∈range H\U,F i) ≤ H*(θ*N) := by
    calc _ ≤ ∑ _i∈range H\U,θ*N := by
          apply sum_le_sum
          intro i hi
          have h := mem_sdiff.mp hi
          exact le_of_lt (lt_of_not_ge (fun ge => h.2 (mem_filter.mpr ⟨h.1,ge⟩)))
         _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          have count := (card_le_card (sdiff_subset (s:=range H) (t:=U))).trans_eq (card_range H)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
  have split := sum_sdiff sub (f:=F)
  have large := up A H U inside sub
  have lr' : η^2*(H*N:ℝ) ≤ 8*(∑ i∈range H,F i) := by simpa only [F,←sum_mul,mul_assoc] using lr
  have big : θ*H*N ≤ ∑ i∈U,F i := by
    dsimp only [θ] at small ⊢
    nlinarith only [lr',split,small]
  have un : ((∑ i∈U,F i):ℝ) ≤ C*N*(U.card+sqrt ((U.card:ℝ)*H)) := by simpa only [F,←sum_mul] using large
  have nr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (by exact_mod_cast np : 1<(N:ℝ))
  have hp : 0<(H:ℝ) := by
    by_contra! nh
    have h := mul_nonpos_of_nonneg_of_nonpos ep.le nh
    linarith
  apply fraction_of_root_bound hp (Nat.cast_nonneg _) uc tp cp
  apply le_of_mul_le_mul_right (a:=(N:ℝ)) _ nr
  exact (big.trans un).trans_eq (by ring)

#print axioms popular_prime_differences
end CunninghamChain.PopularGaps
