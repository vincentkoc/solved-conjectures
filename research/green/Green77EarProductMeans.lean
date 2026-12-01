import Mathlib

/-! A bound for a common lower bound of cyclic products. The two length
factors have the same mean because the predecessor map is a permutation. -/

open Finset

namespace Green77EarProductMeans

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def mean (f : ι → ℝ) := (∑ i,f i)/(Fintype.card ι:ℝ)

theorem prod_bound (f : ι → ℝ) (hf : ∀ i,0≤f i) : ∏ i,f i ≤ (mean f)^(Fintype.card ι) := by
  have hn : 0<(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have pos : 0≤ ∏ i,f i := prod_nonneg (fun i _ => hf i)
  have h : (∏ i,f i)^((Fintype.card ι:ℝ)⁻¹) ≤ mean f := by
    simpa [mean] using Real.geom_mean_le_arith_mean (univ : Finset ι) (fun _ => 1) f
      (fun _ _ => zero_le_one) (by simpa using hn) (fun i _ => hf i)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg pos _) h (Fintype.card ι)
  have eq : ((∏ i,f i)^((Fintype.card ι:ℝ)⁻¹))^(Fintype.card ι) = ∏ i,f i := by
    rw [← Real.rpow_natCast,← Real.rpow_mul pos,inv_mul_cancel₀ hn.ne',Real.rpow_one]
  rwa [eq] at hpow

theorem seven_factors (σ : Equiv.Perm ι) (l s v : ι → ℝ)
    (hl : ∀ i,0≤l i) (hs : ∀ i,0 ≤ s i) (hv : ∀ i,0≤v i) (d : ℝ)
    (hd : 0≤d) (lower : ∀ i,d ≤ l (σ i)^2*l i^2*s i^2*v i) :
    d ≤ (mean l)^4*(mean s)^2*mean v := by
  have hp := prod_le_prod (s:=univ) (fun _ _ => hd) (fun i _ => lower i)
  simp only [prod_const,card_univ,prod_mul_distrib,Finset.prod_pow] at hp
  rw [Equiv.prod_comp σ l] at hp
  have tl := prod_bound l hl
  have ts := prod_bound s hs
  have tv := prod_bound v hv
  have pos (f : ι → ℝ) (h : ∀ i,0≤f i) : 0 ≤ mean f :=
    div_nonneg (sum_nonneg (fun i _ => h i)) (Nat.cast_nonneg _)
  have hprod : d^(Fintype.card ι) ≤
      ((mean l)^(Fintype.card ι))^2*((mean l)^(Fintype.card ι))^2*
        ((mean s)^(Fintype.card ι))^2*(mean v)^(Fintype.card ι) := by
    apply hp.trans
    have pl : 0 ≤ ∏ i,l i := prod_nonneg (fun i _ => hl i)
    have ps : 0 ≤ ∏ i,s i := prod_nonneg (fun i _ => hs i)
    have pv : 0 ≤ ∏ i,v i := prod_nonneg (fun i _ => hv i)
    have ml := pos l hl
    have ms := pos s hs
    have mv := pos v hv
    gcongr
  have eq (x y z : ℝ) (n : ℕ) : (x^n)^2*(x^n)^2*(y^n)^2*z^n=(x^4*y^2*z)^n := by
    simp only [mul_pow,← pow_mul]
    ring
  rw [eq] at hprod
  have mv := pos v hv
  exact le_of_pow_le_pow_left₀ Fintype.card_ne_zero (by positivity) hprod

end Green77EarProductMeans
