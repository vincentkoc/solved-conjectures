import ThetaHardyGridVariation

/-! Elementary common-grid proof of the Hardy-row Farey approximation of Liu and Zhang. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyFareyEstimate
open ThetaHardyGridVariation ThetaRationalRows
open ThetaDiagonal (U rep sign)

def wave (u v t : ℕ) : ℝ := (-1 : ℝ)^(t/v+t/u)

lemma variation (u v q : ℕ) :
    ∑ t ∈ range q, |wave u v (t+1)-wave u v t| ≤ 2*((q/u : ℕ)+(q/v : ℕ) : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h₁ := Nat.div_le_div_right (Nat.le_succ q) (c:=u)
    have h₂ := Nat.div_le_div_right (Nat.le_succ q) (c:=v)
    change q/u ≤ (q+1)/u at h₁
    change q/v ≤ (q+1)/v at h₂
    rw [sum_range_succ]
    by_cases hh : (q+1)/u=q/u ∧ (q+1)/v=q/v
    · simp only [wave,hh.1,hh.2,sub_self,abs_zero,add_zero]
      exact ih
    · have h₃ : q/u+q/v+1 ≤ (q+1)/u+(q+1)/v := by omega
      have hr : (q/u : ℕ)+(q/v : ℕ)+1 ≤ ((q+1)/u : ℕ)+((q+1)/v : ℕ) := h₃
      have hR : ((q/u : ℕ) : ℝ)+(q/v : ℕ)+1 ≤ ((q+1)/u : ℕ)+((q+1)/v : ℕ) := by exact_mod_cast hr
      have hh := abs_sub (wave u v (q+1)) (wave u v q)
      simp only [wave,abs_pow,abs_neg,abs_one,one_pow] at hh
      change |wave u v (q+1)-wave u v q| ≤ 1+1 at hh
      linarith only [ih,hh,hR]

lemma grid_at {u v : ℕ} (hu : 0<u) (hv : 0<v) (k p : ℕ) :
    wave u v (u*v*k/p)=(-1 : ℝ)^(u*k/p+v*k/p) := by
  unfold wave
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  rw [show u*v*k=u*k*v by ring,Nat.mul_div_mul_right _ _ hv]
  rw [show u*k*v=v*k*u by ring,Nat.mul_div_mul_right _ _ hu]

private lemma sign_floor {p a : ℕ} [Fact p.Prime] (A : U p) (ha : (A : ZMod p)=a)
    (hp : p%2=1) (x : U p) :
    sign (A*x)=(-1 : ℤ)^(a*rep x+1+a*rep x/p) := by
  have hr : rep (A*x)=a*rep x%p := by
    change ((A : ZMod p)*(x : ZMod p)).val=_
    rw [ha,← ZMod.natCast_zmod_val (x : ZMod p),← Nat.cast_mul,ZMod.val_natCast]
    rfl
  have he := congrArg (·%2) (Nat.mod_add_div (a*rep x) p)
  change (a*rep x%p+p*(a*rep x/p))%2=(a*rep x)%2 at he
  rw [← hr,Nat.add_mod,Nat.mul_mod p,hp,one_mul] at he
  simp only [sign,neg_one_pow_eq_ite,Nat.even_iff]
  split_ifs <;> omega

theorem exact_grid {p u v : ℕ} [Fact p.Prime] (hp : p%2=1) (hu : 0<u) (hv : 0<v)
    (a b : U p) (ha : (a : ZMod p)=u) (hb : (b : ZMod p)=v) :
    (row (a/b) : ℝ)+1 =
      ∑ k ∈ range p, (((-1 : ℝ)^(u+v))^k*wave u v (u*v*k/p)) := by
  let f (k : ℕ) : ℤ := (-1 : ℤ)^((u+v)*k+u*k/p+v*k/p)
  have hrow : row (a/b) = ∑ x : U p, sign (b*x)*sign (a*x) := by
    unfold row
    apply Fintype.sum_equiv (Equiv.mulLeft b).symm
    intro x
    simp [div_eq_mul_inv,mul_assoc]
  have hf (x : U p) : sign (b*x)*sign (a*x) = f (rep x) := by
    rw [sign_floor b hb hp,sign_floor a ha hp,← pow_add]
    unfold f
    simp only [neg_one_pow_eq_ite,Nat.even_iff,Nat.add_mul]
    split_ifs <;> omega
  rw [hrow]
  simp_rw [hf]
  rw [← ThetaDiagonal.sum_units f,sum_Ico_eq_sub _ (Fact.out : p.Prime).pos]
  simp only [sum_range_one,f,Nat.mul_zero,Nat.zero_div,Nat.zero_add,pow_zero]
  push_cast
  rw [sub_add_cancel]
  apply sum_congr rfl
  intro k _
  rw [grid_at hu hv,← pow_mul,← pow_add]
  congr 1
  omega

theorem individual {p u v : ℕ} [Fact p.Prime] (hp : p%2=1) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (a b : U p) (ha : (a : ZMod p)=u) (hb : (b : ZMod p)=v) :
    |(row (a/b) : ℝ)-(if u%2=1 ∧ v%2=1 then (p : ℝ)/(u*v : ℕ) else 0)| ≤
      2*((u : ℝ)+v)+2 := by
  let f := wave u v
  have hqr := Nat.mul_pos hu hv
  have hpr := (Fact.out : p.Prime).pos
  have hrow := exact_grid hp hu hv a b ha hb
  have hV := variation u v (u*v)
  rw [Nat.mul_div_cancel_left _ hu,Nat.mul_div_cancel _ hv] at hV
  change ∑ t ∈ range (u*v), |f (t+1)-f t| ≤ _ at hV
  by_cases h : u%2=1 ∧ v%2=1
  · rw [if_pos h]
    have he : Even (u+v) := Nat.even_iff.mpr (by omega)
    simp only [he.neg_one_pow,one_pow,one_mul] at hrow
    have hs : ∑ t ∈ range (u*v), f t=1 := by
      dsimp [f,wave]
      exact_mod_cast parity_grid_sum h.1 h.2 hc
    have hh := error hpr hqr f
    rw [hs,mul_one] at hh
    change (row (a/b) : ℝ)+1=∑ k ∈ range p, f (u*v*k/p) at hrow
    rw [← hrow] at hh
    have hh' := abs_le.mp (hh.trans hV)
    apply abs_le.mpr
    constructor <;> linarith only [hh'.1,hh'.2]
  · rw [if_neg h,sub_zero]
    have hn : ¬Even (u+v) := by
      intro he
      have he := Nat.even_iff.mp he
      have hd₁ : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
      have hd₂ : 2 ∣ v := Nat.dvd_of_mod_eq_zero (by omega)
      have hd := Nat.dvd_gcd hd₁ hd₂
      rw [hc] at hd
      omega
    have hsg : (-1 : ℝ)^(u+v) = -1 := by rw [neg_one_pow_eq_ite,if_neg hn]
    rw [hsg] at hrow
    have he := alternating hpr hqr f
    change (row (a/b) : ℝ)+1=∑ k ∈ range p, (-1 : ℝ)^k*f (u*v*k/p) at hrow
    rw [← hrow] at he
    have hmag : |f (u*v)|=1 := by simp [f,wave,abs_pow]
    rw [hmag] at he
    have hh := abs_le.mp he
    apply abs_le.mpr
    constructor <;> linarith only [hV,hh.1,hh.2]

#print axioms exact_grid
#print axioms individual
end Arxiv.«2501.03234».ThetaHardyFareyEstimate
