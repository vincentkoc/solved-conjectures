import ThetaRationalRowGrid

/-! Uniform error for the common-grid approximation of an individual Hardy row. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaRationalRowApproximation
open ThetaDiagonal (U)
open ThetaRationalRows

private def edge (p q t : ℕ) := (t*p+(q-1))/q

private lemma edge_spec {p q : ℕ} (hq : 0<q) (t : ℕ) :
    t*p ≤ q*edge p q t ∧ q*edge p q t < t*p+q := by
  have h₁ := Nat.div_mul_le_self (t*p+(q-1)) q
  have h₂ := Nat.lt_mul_div_succ (t*p+(q-1)) hq
  rw [Nat.mul_add_one] at h₂
  unfold edge
  rw [Nat.mul_comm (_/q) q] at h₁
  omega

private lemma edge_le {p q t k : ℕ} (hq : 0<q) :
    edge p q t ≤ k ↔ t*p ≤ q*k := by
  have h := edge_spec (p:=p) hq t
  constructor
  · exact fun he => h.1.trans (Nat.mul_le_mul_left q he)
  · intro he
    by_contra! hn
    have hh := Nat.mul_le_mul_left q (show k+1 ≤ edge p q t by omega)
    rw [Nat.mul_add_one] at hh
    omega

private theorem cell {p q : ℕ} (hp : 0<p) (hq : 0<q) {t : ℕ} (ht : t<q) :
    ((range p).filter fun k => q*k/p=t) = Ico (edge p q t) (edge p q (t+1)) := by
  ext k
  have hlt : k<edge p q (t+1) ↔ q*k < (t+1)*p := by simpa only [not_le] using (not_congr (edge_le (p:=p) (q:=q) (t:=t+1) (k:=k) hq))
  simp only [mem_filter,mem_range,mem_Ico,edge_le hq,hlt]
  constructor
  · rintro ⟨_,he⟩
    exact ⟨(Nat.le_div_iff_mul_le hp).mp he.ge,(Nat.div_lt_iff_lt_mul hp).mp (show q*k/p<t+1 by omega)⟩
  · rintro ⟨hl,hu⟩
    have hh := Nat.mul_le_mul_right p (show t+1 ≤ q by omega)
    have hk : k<p := by_contra fun hn => (Nat.not_lt_of_ge (hh.trans (Nat.mul_le_mul_left q (Nat.le_of_not_gt hn)))) hu
    exact ⟨hk,le_antisymm (by have := (Nat.div_lt_iff_lt_mul hp).mpr hu; omega)
      ((Nat.le_div_iff_mul_le hp).mpr hl)⟩

theorem grid_error {p q : ℕ} (hp : 0<p) (hq : 0<q) (f : ℕ → ℝ)
    (hf : ∀ t, |f t| ≤ 1) (hs : ∑ t ∈ range q, f t = 1) :
    |(∑ k ∈ range p, f (q*k/p))-(p : ℝ)/q| ≤ q := by
  let count (t : ℕ) := ((range p).filter fun k => q*k/p=t).card
  have hz {t : ℕ} (ht : t<q) : |(count t : ℝ)-(p : ℝ)/q| ≤ 1 := by
    have h₁ := edge_spec (p:=p) hq t
    have h₂ := edge_spec (p:=p) hq (t+1)
    have he : edge p q t ≤ edge p q (t+1) :=
      (edge_le hq).mpr ((Nat.mul_le_mul_right p (by omega : t ≤ t+1)).trans h₂.1)
    simp only [Nat.add_one_mul] at h₂
    have hc : count t = edge p q (t+1)-edge p q t := by simp [count,cell hp hq ht]
    have h₃ : q*count t ≤ p+q := by
      rw [hc,Nat.mul_sub]
      omega
    have h₄ : p ≤ q*count t+q := by
      rw [hc,Nat.mul_sub]
      omega
    have hqr : (0 : ℝ)<q := Nat.cast_pos.mpr hq
    have hl : (p : ℝ) ≤ q*count t+q := by exact_mod_cast h₄
    have hu : (q : ℝ)*count t ≤ p+q := by exact_mod_cast h₃
    apply abs_sub_le_iff.mpr
    constructor
    · have h := (le_div_iff₀ hqr).mpr (show ((count t : ℝ)-1)*q ≤ p by linarith)
      linarith
    · have h := (div_le_iff₀ hqr).mpr (show (p : ℝ) ≤ ((count t : ℝ)+1)*q by linarith)
      linarith
  have hsum : (∑ k ∈ range p, f (q*k/p)) = ∑ t ∈ range q, (count t : ℝ)*f t := by
    rw [← sum_fiberwise_of_maps_to (g:=fun k => q*k/p) (t:=range q)
      (fun k hk => mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hq)))]
    apply sum_congr rfl
    intro t _
    calc
      _ = ∑ _k ∈ (range p).filter (fun k => q*k/p=t), f t :=
        sum_congr rfl fun k hk => congrArg f (mem_filter.mp hk).2
      _ = _ := by simp [count]
  rw [hsum,← mul_one ((p : ℝ)/q),← hs,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ range q, |(count t : ℝ)*f t-((p : ℝ)/q)*f t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ range q, (1 : ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [← sub_mul,abs_mul]
      simpa using mul_le_mul (hz (mem_range.mp ht)) (hf t) (abs_nonneg _) zero_le_one
    _ = _ := by simp

theorem row_error {p u v : ℕ} [Fact p.Prime] (hu : u%2=1) (hv : v%2=1)
    (hc : u.Coprime v) (hp : p%2=1)
    (a b : U p) (ha : (a : ZMod p)=u) (hb : (b : ZMod p)=v) :
    |(row (a/b) : ℝ)-(p : ℝ)/(u*v : ℕ)| ≤ (u*v : ℕ)+1 := by
  have hu' : 0<u := by omega
  have hv' : 0<v := by omega
  let f (t : ℕ) := (-1 : ℝ)^(t/v+t/u)
  have hsum : ∑ t ∈ range (u*v), f t = 1 := by
    dsimp [f]
    exact_mod_cast parity_grid_sum hu hv hc
  have hg := grid_error (Fact.out : p.Prime).pos (Nat.mul_pos hu' hv') f
    (fun t => by simp [f,abs_pow]) hsum
  have he (k : ℕ) : f (u*v*k/p) = (-1 : ℝ)^(u*k/p+v*k/p) := by
    unfold f
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    rw [show u*v*k=u*k*v by ring,Nat.mul_div_mul_right _ _ hv']
    rw [show u*k*v=v*k*u by ring,Nat.mul_div_mul_right _ _ hu']
  simp_rw [he] at hg
  rw [row_ratio_floor_sum hu hv hp a b ha hb]
  push_cast
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  rw [sum_range_succ'] at hg
  simp only [Nat.mul_zero,Nat.zero_div,Nat.zero_add,pow_zero,Nat.succ_sub_one] at hg ⊢
  have hh := abs_le.mp hg
  apply abs_le.mpr
  push_cast at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]

#print axioms grid_error
#print axioms row_error
end Arxiv.«2501.03234».ThetaRationalRowApproximation
