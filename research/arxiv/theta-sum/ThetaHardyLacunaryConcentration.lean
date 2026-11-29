import ThetaHardyMeasureContraction

/-! A lacunary chain of prime coordinates gives geometric concentration at every positive degree. -/
noncomputable section
open Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyLacunaryConcentration
open ThetaHardyOrbitEscape ThetaHardyOrbitDisplacement ThetaHardyFlipTerms ThetaHardyFlipConcentration

def stride (d : ℝ) := ⌈4*budget d+2⌉₊
lemma stride_bound (d : ℝ) : 4*budget d+2 ≤ stride d := Nat.le_ceil _
lemma stride_two (d : ℝ) : 2 ≤ stride d := by
  have h : (2:ℝ) ≤ stride d := by linarith only [stride_bound d,two_le d]
  exact_mod_cast h

def successor (K n : ℕ) := if h : K*n=0 then 3 else (Nat.exists_prime_lt_and_le_two_mul (K*n) h).choose
lemma spec {K n : ℕ} (h : 0<K*n) : (successor K n).Prime ∧ K*n<successor K n ∧ successor K n ≤ (2*K)*n := by
  unfold successor
  rw [dif_neg h.ne']
  simpa only [mul_assoc] using (Nat.exists_prime_lt_and_le_two_mul (K*n) h.ne').choose_spec

def chain (K b : ℕ) : ℕ → ℕ
  | 0 => b
  | n+1 => successor K (chain K b n)

lemma lower_bound {K b : ℕ} (hk : 1 ≤ K) (hb : 0<b) (n : ℕ) : b ≤ chain K b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pos : 0<chain K b n := hb.trans_le ih
    exact ih.trans ((Nat.le_mul_of_pos_left _ hk).trans (spec (Nat.mul_pos hk pos)).2.1.le)

lemma prime_at {K b : ℕ} (hk : 1 ≤ K) (hp : b.Prime) (n : ℕ) : (chain K b n).Prime := by
  cases n with
  | zero => exact hp
  | succ n =>
    exact (spec (Nat.mul_pos hk (hp.pos.trans_le (lower_bound hk hp.pos n)))).1

lemma upper_bound {K b : ℕ} (hk : 1 ≤ K) (hb : 0<b) (n : ℕ) : chain K b n ≤ b*(2*K)^n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    have H := (spec (Nat.mul_pos hk (hb.trans_le (lower_bound hk hb n)))).2.2
    exact H.trans ((Nat.mul_le_mul_left (2*K) ih).trans_eq (by rw [pow_succ];ring))

def rad (d : ℝ) (p : ℕ) := scale p d/4
def mesh (d : ℝ) := (1/(2*(stride d:ℝ)))^(1+d)

lemma next_radius {d : ℝ} (hd : 0<d) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (gap : stride d*p ≤ q) : rad d q+budget d*scale q d ≤ rad d p := by
  have P : (0:ℝ)<p := by exact_mod_cast hp.pos
  have Q : (0:ℝ)<q := by exact_mod_cast hq.pos
  have K : (1:ℝ) ≤ stride d := by exact_mod_cast (show 1 ≤ stride d by have := stride_two d;omega)
  have h : (stride d:ℝ)*(1/(q:ℝ)) ≤ 1/(p:ℝ) := by
    field_simp
    exact_mod_cast gap
  have L := rpow_le_rpow (mul_nonneg (zero_le_one.trans K) (by positivity)) h (show 0 ≤ 1+d by linarith)
  rw [Real.mul_rpow (zero_le_one.trans K) (by positivity)] at L
  have e := Real.rpow_le_rpow_of_exponent_le K (show (1:ℝ) ≤ 1+d by linarith)
  rw [rpow_one] at e
  have g := (mul_le_mul_of_nonneg_right ((stride_bound d).trans e) (scale_pos hq d).le).trans L
  change scale q d/4+budget d*scale q d ≤ scale p d/4
  change (4*budget d+2)*scale q d ≤ scale p d at g
  nlinarith only [g,scale_pos hq d]

theorem geometric {d : ℝ} (hd : 0<d) :
    ∃ b : ℕ,b.Prime ∧ ∀ t : ℝ,∀ n : ℕ,mass d t (rad d b*mesh d^n) ≤ fraction d^n := by
  obtain ⟨P,hP⟩ := ThetaHardyMeasureContraction.eventual hd
  obtain ⟨b,hb,hprime⟩ := Nat.exists_infinite_primes P
  let K := stride d
  have hk : 1 ≤ K := by have := stride_two d;change 1 ≤ stride d;omega
  have pos (n : ℕ) := prime_at hk hprime n
  have G (t : ℝ) (n : ℕ) : mass d t (rad d (chain K b n)) ≤ fraction d^n := by
    induction n with
    | zero => simp [mass]
    | succ n ih =>
      let q := chain K b (n+1)
      have gap := (spec (Nat.mul_pos hk (pos n).pos)).2.1.le
      have H := hP q (hb.trans (lower_bound hk hprime.pos _)) (pos _) t (rad d q) (rad d (chain K b n))
        le_rfl (next_radius hd (pos _) (pos _) gap)
      exact H.trans ((mul_le_mul_of_nonneg_left ih (fraction_pos d).le).trans_eq (pow_succ' ..).symm)
  refine ⟨b,hprime,fun t n => (mono ?_ d t).trans (G t n)⟩
  have e := upper_bound hk hprime.pos n
  have v := one_div_le_one_div_of_le (show (0:ℝ)<chain K b n by exact_mod_cast (pos n).pos)
    (show (chain K b n:ℝ) ≤ b*(2*(K:ℝ))^n by exact_mod_cast e)
  have base : (1/(b:ℝ))*(1/(2*(K:ℝ)))^n ≤ 1/(chain K b n:ℝ) := by
    rw [one_div_pow,one_div_mul_one_div]
    exact v
  have H := rpow_le_rpow (by positivity : (0:ℝ) ≤ (1/(b:ℝ))*(1/(2*(K:ℝ)))^n) base (show 0 ≤ 1+d by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity),← rpow_pow_comm (by positivity)] at H
  change ((1/(b:ℝ))^(1+d)/4)*((1/(2*(K:ℝ)))^(1+d))^n ≤ (1/(chain K b n:ℝ))^(1+d)/4
  linarith only [H]

#print axioms geometric
end Arxiv.«2501.03234».ThetaHardyLacunaryConcentration
