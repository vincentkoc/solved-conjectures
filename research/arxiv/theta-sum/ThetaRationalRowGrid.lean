import ThetaRationalRows

/-! Sampled rational parity waves at arbitrary prime denominators. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaRationalRowGrid
open ThetaDiagonal (U)
open ThetaRationalRows

private def sample (p q : ℕ) (z : ℕ × ℕ) := p*z.1/q + 1 + z.2

private lemma sample_spec {p q : ℕ} (hq : 0 < q) (hp : q ≤ p) {z : ℕ × ℕ}
    (hz : z ∈ range q ×ˢ range (p/q-1)) :
    sample p q z < p ∧ q*sample p q z/p = z.1 := by
  obtain ⟨ht,hj⟩ := mem_product.mp hz
  have ht := mem_range.mp ht
  have hj := mem_range.mp hj
  have hP : 0 < p := hq.trans_le hp
  have hpos := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hp : 1*q ≤ p)
  have hfloor := Nat.div_mul_le_self (p*z.1) q
  have hmore := Nat.lt_mul_div_succ (p*z.1) hq
  have hlen := Nat.mul_le_mul_left q (show 1+z.2 < p/q by omega).le
  have hgap := Nat.mul_le_mul_left q (show 1+z.2+1 ≤ p/q by omega)
  have hs := Nat.div_mul_le_self p q
  have hlo : p*z.1 ≤ q*sample p q z := by unfold sample; nlinarith [Nat.zero_le (q*z.2)]
  have hhi : q*sample p q z < p*(z.1+1) := by unfold sample; nlinarith
  constructor
  · by_contra! h
    have := Nat.mul_le_mul_left q h
    have := Nat.mul_le_mul_left p (show z.1+1 ≤ q by omega)
    nlinarith
  · exact Nat.div_eq_of_lt_le (by simpa [mul_comm] using hlo) (by simpa [mul_comm] using hhi)

private theorem grid_lower (p q : ℕ) (hq : 0 < q) (hp : q ≤ p)
    (f : ℕ → ℤ) (hf : ∀ t, -1 ≤ f t) (hs : ∑ t ∈ range q, f t = 1) :
    ((p/q-1 : ℕ) : ℤ)*(1+q) ≤ ∑ k ∈ range p, (f (q*k/p)+1) := by
  let A := range q ×ˢ range (p/q-1)
  have hi : Set.InjOn (sample p q) A := by
    intro x hx y hy he
    have a := (sample_spec hq hp hx).2
    have b := (sample_spec hq hp hy).2
    rw [he,b] at a
    apply Prod.ext a.symm
    unfold sample at he
    rw [a] at he
    omega
  have hsub : A.image (sample p q) ⊆ range p := by
    rintro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (sample_spec hq hp hz).1
  calc
    _ = ∑ z ∈ A, (f z.1+1) := by
      simp [A,sum_product,sum_add_distrib,hs,← mul_sum, Nat.cast_sub (show 1 ≤ p/q by simpa using (Nat.le_div_iff_mul_le hq).mpr (by simpa using hp))]
      <;> ring
    _ = ∑ k ∈ A.image (sample p q), (f (q*k/p)+1) := by
      rw [sum_image hi]
      exact sum_congr rfl fun z hz => by rw [(sample_spec hq hp hz).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by linarith only [hf (q*k/p)])

theorem row_lower {p u v : ℕ} [Fact p.Prime] (hu : u%2=1) (hv : v%2=1)
    (hc : u.Coprime v) (hp : p%2=1) (hq : u*v ≤ p)
    (a b : U p) (ha : (a : ZMod p)=u) (hb : (b : ZMod p)=v) :
    ((p/(u*v)-1 : ℕ) : ℤ)*(1+u*v) - p - 1 ≤ row (a/b) := by
  let f (t : ℕ) := (-1 : ℤ)^(t/v+t/u)
  have hu' : 0 < u := by omega
  have hv' : 0 < v := by omega
  have hs := grid_lower p (u*v) (mul_pos hu' hv') hq f
    (fun t => by dsimp [f]; rw [neg_one_pow_eq_ite]; split <;> omega)
    (parity_grid_sum hu hv hc)
  have hw (k : ℕ) : f (u*v*k/p) = (-1 : ℤ)^(u*k/p+v*k/p) := by
    unfold f
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    rw [show u*v*k=u*k*v by ring,Nat.mul_div_mul_right _ _ hv']
    rw [show u*k*v=v*k*u by ring,Nat.mul_div_mul_right _ _ hu']
  rw [sum_add_distrib] at hs
  simp only [hw,sum_const,card_range,nsmul_eq_mul,mul_one] at hs
  rw [row_ratio_floor_sum hu hv hp a b ha hb]
  have hP := (Fact.out : p.Prime).pos
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  rw [sum_range_succ'] at hs
  simp only [Nat.mul_zero,Nat.zero_div,Nat.zero_add,pow_zero,Nat.succ_sub_one] at hs ⊢
  simp only [Nat.cast_mul] at hs
  linarith

theorem large {p u v : ℕ} [Fact p.Prime] (hu : u%2=1) (hv : v%2=1)
    (hc : u.Coprime v) (hp : p%2=1) (hq : 16*(u*v)^2 ≤ p)
    (a b : U p) (ha : (a : ZMod p)=u) (hb : (b : ZMod p)=v) :
    (p : ℤ) ≤ 2*(u*v : ℕ)*row (a/b) := by
  let q := u*v
  have hpos : 0 < q := Nat.mul_pos (by omega : 0<u) (by omega : 0<v)
  have hqp : q ≤ p := by change 16*q^2 ≤ p at hq; nlinarith [Nat.le_mul_self q]
  have hf : 1 ≤ p/q := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hqp)
  have hs := row_lower hu hv hc hp hqp a b ha hb
  change ((p/q-1 : ℕ) : ℤ)*(1+(u : ℤ)*v) - p - 1 ≤ row (a/b) at hs
  rw [← Nat.cast_mul, Nat.cast_sub hf] at hs
  change ((p/q : ℕ) - (1 : ℤ))*(1+(q : ℤ)) - p - 1 ≤ row (a/b) at hs
  have hr : (p : ℤ) < (q : ℤ)*((p/q : ℕ)+1 : ℤ) := by exact_mod_cast Nat.lt_mul_div_succ p hpos
  have hh : (p/q : ℕ) - 2*(q : ℤ)-2 ≤ row (a/b) := by linarith only [hs,hr]
  have hmul := mul_le_mul_of_nonneg_left hh (by exact_mod_cast hpos.le : (0 : ℤ) ≤ q)
  have hbig : 16*(q : ℤ)^2 ≤ p := by exact_mod_cast hq
  have h₁ : (1 : ℤ) ≤ q := by exact_mod_cast hpos
  change (p : ℤ) ≤ 2*(q : ℤ)*row (a/b)
  nlinarith only [hr,hmul,hbig,h₁,mul_nonneg (show 0 ≤ (q : ℤ)-1 by omega) (show (0 : ℤ) ≤ q by omega)]

#print axioms row_lower
#print axioms large
end Arxiv.«2501.03234».ThetaRationalRowGrid
