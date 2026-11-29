import Green33CoreSpectralSigns
import Mathlib
/-! Products in the multiplicative frequency group prevent cancellation
of invariant signs at primes five modulo eight. -/
namespace Green33MooreOrbit
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- A sign pattern stable under an order-four multiplier cannot be
balanced on 4s nonzero frequencies when s is odd. -/
theorem invariant_sum_ne_zero (s : ℕ) (odd : Odd s) (size : p=4*s+1)
    (h : (ZMod p)ˣ) (fourth : (h:ZMod p)^2 = -1)
    (e : (ZMod p)ˣ→ℤ) (bits : ∀ i,e i=1 ∨ e i= -1) (stable : ∀ i,e (h*i)=e i) :
    (∑ i,e i) ≠ 0 := by
  classical
  let S := univ.filter (fun i => e i=1)
  have member (i : (ZMod p)ˣ) : h*i∈S ↔ i∈S := by simp [S,stable]
  have per (i : (ZMod p)ˣ) : e i=2*(if i∈S then 1 else 0)-1 := by
    rcases bits i with eq|eq <;> simp [S,eq]
  have total : (∑ i,e i)=2*(S.card:ℤ)-Fintype.card (ZMod p)ˣ := by
    simp only [per,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [←sum_filter];simp
  have perm : (∏ i∈S, h*i) = ∏ i∈S, i := by
    apply prod_bij' (fun i _ => h*i) (fun i _ => h⁻¹*i)
    · exact fun i hi => (member i).mpr hi
    · intro i hi; apply (member _).mp; simpa using hi
    · simp
    · simp
    · simp
  rw [prod_mul_distrib,prod_const] at perm
  have eq : h^S.card=1 := by exact mul_right_cancel (show h^S.card*(∏ i∈S,i)=1*(∏ i∈S,i) by simpa using perm)
  intro cancel
  rw [total,Fintype.card_units,ZMod.card] at cancel
  have count : S.card=2*s := by omega
  have hn : ((h:ZMod p)^2)^s=1 := by
    simpa only [←pow_mul,←count,Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val eq
  rw [fourth,odd.neg_one_pow] at hn
  have pn : p≠2 := by omega
  have two : (2:ZMod p)≠0 := by
    have pos := (Fact.out : p.Prime).two_le
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply two
  linear_combination -hn

/-- The central integral trace gives a nonzero bounded slope for the
real square-root scale. The approximation is uniform at the chosen prime. -/
theorem quarter_readout (s : ℕ) (odd : Odd s) (size : p=4*s+1)
    (h : (ZMod p)ˣ) (fourth : (h:ZMod p)^2 = -1)
    (x : (ZMod p)ˣ→ℝ) (f : (ZMod p)ˣ→(ZMod p)ˣ) (same : ∀ i,x (h*i)=x i)
    (R : ℝ) (large : 3≤R) (law : ∀ i,|x i^2+x (f i)-R^2|≤1)
    (t : ℤ) (trace : (∑ i,x i)=t) :
    ∃ u z:ℤ, u≠0 ∧ |u|≤2*p ∧ |(z:ℝ)-R*u|≤(3*p)/R := by
  classical
  obtain ⟨σ,unit,rate⟩:=Green33CoreSpectrum.sign_expansion_bounded f x R 1 (by norm_num) (by linarith) law
  let e (i:(ZMod p)ˣ):ℤ:= if 0≤x i then 1 else -1
  have bits (i) : e i=1 ∨ e i= -1 := by dsimp [e]; split <;> simp
  have rbound : ((1:ℝ)+2)/2/R ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have es (i) : σ i=(e i:ℝ) := by
    have b:=abs_le.mp ((rate i).trans rbound)
    rcases unit i with v|v <;> rcases unit (f i) with w|w <;> rw [v,w] at b <;>
      first | (rw [v]; simp [e,show 0≤x i by linarith only [b.1,large]])
            | (rw [v]; simp [e,show ¬0≤x i by linarith only [b.2,large]])
  have stable (i) : e (h*i)=e i := by simp [e,same]
  have non:=invariant_sum_ne_zero s odd size h fourth e bits stable
  have cap : |∑ i,e i|≤(Fintype.card (ZMod p)ˣ:ℤ) :=
    (abs_sum_le_sum_abs ..).trans (by
      have each (i:(ZMod p)ˣ) : |e i|≤1 := by rcases bits i with hz|hz <;> simp [hz]
      simpa using (sum_le_sum (s:=univ) (fun i _=>each i)))
  let a (i:(ZMod p)ˣ):ℝ:= x i-σ i*R+σ i*σ (f i)/2
  have bound : |∑ i,a i| ≤ Fintype.card (ZMod p)ˣ*(((1:ℝ)+2)/2/R) := calc
    _ ≤ ∑ i,|a i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _:(ZMod p)ˣ,((1:ℝ)+2)/2/R := sum_le_sum (fun i _=>rate i)
    _ = _ := by simp
  have id : 2*(∑ i,a i)=2*t-2*R*∑ i,(e i:ℝ)+∑ i,(e i:ℝ)*e (f i) := by
    simp only [a,es,sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_div,trace];ring
  refine ⟨2*∑ i,e i, 2*t+∑ i,e i*e (f i),mul_ne_zero (by decide) non,?_,?_⟩
  · rw [abs_mul]; norm_num;rw [Fintype.card_units,ZMod.card] at cap
    omega
  · push_cast
    rw [show 2*(t:ℝ)+(∑ i,(e i:ℝ)*e (f i))-R*(2*∑ i,(e i:ℝ))=2*∑ i,a i by linarith only [id],abs_mul]
    norm_num
    rw [Fintype.card_units,ZMod.card] at bound
    have rp : 0<R := by linarith
    have lp : (((p-1:ℕ):ℝ))≤p := by exact_mod_cast Nat.sub_le p 1
    calc
      _ ≤ 2*((p:ℝ)*((1+2)/2/R)) := by
        exact mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_right lp (by positivity))) (by norm_num)
      _ = _ := by ring

#print axioms quarter_readout
end Green33MooreOrbit
