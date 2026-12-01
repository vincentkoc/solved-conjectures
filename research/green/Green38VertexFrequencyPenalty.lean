import Green38RegularizedVertexTilt
import Green38ProductMarginalEntropy

/-! A finite-block marginal stability bound for Green 38's seven-cycle codes. -/

namespace Green38VertexFrequencyPenalty

open Green38HeptagonEdgeHarmonics Green38HeptagonKernelTangent Green38HeptagonSpectralSlack
open Green38RegularizedVertexTilt Green38ProductMarginalEntropy Green38ShiftedHandleNorm Finset

noncomputable def freq {n : ℕ} (A : Finset (Fin n → Vertex)) (i : Fin n) (a : Vertex) : ℝ :=
  (∑ x ∈ A, if x i = a then (1:ℝ) else 0) / A.card

theorem freq_sum {n : ℕ} {A : Finset (Fin n → Vertex)} (hA : A.Nonempty) (i : Fin n) :
    ∑ a, freq A i a = 1 := by
  classical
  simp only [freq,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [hA.card_ne_zero]

theorem freq_le_one {n : ℕ} {A : Finset (Fin n → Vertex)} (hA : A.Nonempty)
    (i : Fin n) (a : Vertex) : freq A i a ≤ 1 := by
  apply (div_le_iff₀ (by exact_mod_cast hA.card_pos : 0 < (A.card:ℝ))).mpr
  calc
    _ ≤ ∑ _x ∈ A, (1:ℝ) := Finset.sum_le_sum fun x _ => by split_ifs <;> norm_num
    _ = _ := by simp

theorem score_mean {n : ℕ} {A : Finset (Fin n → Vertex)} (hA : A.Nonempty)
    (i : Fin n) (a : Vertex) :
    (∑ x ∈ A, signal (x i-a)) / A.card = 7*freq A i a-1 := by
  have he (x : Fin n → Vertex) : signal (x i-a) = 7*(if x i=a then 1 else 0)-1 := by
    simp [signal,sub_eq_zero, mul_ite]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [sum_const,nsmul_eq_mul,mul_one,freq]
  field_simp [show (A.card:ℝ)≠0 by exact_mod_cast hA.card_ne_zero]

theorem finite_penalty :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (A : Finset (Fin n → Vertex)), A.Nonempty →
      Green38.IntersectsOnlyAtZero A →
      Real.log A.card + δ*∑ i, (∑ a, |freq A i a-1/7|)^2 ≤ n*Real.log Green38.C₂ := by
  classical
  obtain ⟨C,hC,hcert⟩ := translated_certificate
  let D := C+144
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨1/(4*D),by positivity,fun n A hA hgood => ?_⟩
  have hmax (i : Fin n) : ∃ a : Vertex, ∀ v : Vertex, freq A i v ≤ freq A i a := by
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (freq A i) Finset.univ_nonempty
    exact ⟨a,fun v => ha _ (Finset.mem_univ v)⟩
  choose a ha using hmax
  let score := fun i => 7*freq A i (a i)-1
  let t := fun i => score i/D
  have hs (i) : 0 ≤ score i := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun v _ => ha i v
    rw [freq_sum hA] at hh
    simpa [score,sub_nonneg] using hh
  have hs' (i) : score i ≤ 6 := by dsimp [score]; linarith [freq_le_one hA i (a i)]
  have ht (i) : 0 ≤ t i := div_nonneg (hs i) hD.le
  have ht' (i) : t i ≤ 1/2 := by
    apply (div_le_iff₀ hD).mpr
    dsimp [D]
    linarith [hs' i]
  choose M hd ho hc using fun i => hcert (a i) (t i)
  have hw := weighted_code A hgood M (fun i x => weight (t i) (x-a i))
    (fun i => 1+C*(t i)^2) (fun _ => by positivity) hd ho hc
  let b := fun i (x : Fin n → Vertex) => signal (x i - a i)
  have hb i x : b i x = -1 ∨ b i x = 6 := by
    dsimp [b,signal]
    split_ifs <;> norm_num
  have he i (x : Fin n → Vertex) : (weight (t i) (x i-a i))^2 = gamma*(1+t i*b i x)^2 := by
    rw [weight,mul_pow,Real.sq_sqrt gamma_pos.le]
  simp_rw [← Finset.prod_pow,he] at hw
  have hlog := log_budget A hA b hb t ht ht' gamma C gamma_pos hC hw
  have he' (i : Fin n) : 2*t i*((∑ x ∈ A, b i x)/A.card) - (C+144)*t i^2 = score i^2/D := by
    dsimp only [b]
    rw [score_mean hA]
    change 2*(score i/D)*score i-D*(score i/D)^2 = _
    field_simp
    ring
  simp_rw [he'] at hlog
  have hpen (i : Fin n) : 1/(4*D) * (∑ v, |freq A i v-1/7|)^2 ≤ score i^2/D := by
    have hv := average_squared_bias (freq A i) (by simp [Vertex]) (freq_sum hA i) (ha i)
    change _ ≤ (7*freq A i (a i)-1)^2/D
    calc
      _ ≤ 1/(4*D)*(4*(7*freq A i (a i)-1)^2) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by field_simp
  rw [Finset.mul_sum]
  apply (add_le_add_right (Finset.sum_le_sum (fun i _ => hpen i)) _).trans
  simpa [← inverse_capacity,Real.log_inv] using hlog

theorem biased_rate {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < Green38.C₂ ∧
      ∀ (n : ℕ) (A : Finset (Fin n → Vertex)), A.Nonempty → Green38.IntersectsOnlyAtZero A →
      (n:ℝ)*ε ≤ ∑ i, (∑ a, |freq A i a-1/7|)^2 → (A.card:ℝ) ≤ r^n := by
  obtain ⟨δ,hδ,hl⟩ := finite_penalty
  have hc : 0 < Green38.C₂ := inverse_capacity ▸ inv_pos.mpr gamma_pos
  let r := Green38.C₂ * Real.exp (-δ*ε)
  have hr : 0 < r := mul_pos hc (Real.exp_pos _)
  have hr' : r < Green38.C₂ := by
    have he := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) hε)
    simpa [r] using mul_lt_mul_of_pos_left he hc
  refine ⟨r,hr,hr',fun n A hn hg hd => ?_⟩
  have ha := hl n A hn hg
  have hs := mul_le_mul_of_nonneg_left hd hδ.le
  have hlog : Real.log (A.card:ℝ) ≤ Real.log (r^n) := by
    rw [Real.log_pow,show Real.log r = Real.log Green38.C₂ + -δ*ε by
      dsimp only [r]
      rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp]]
    nlinarith
  exact (Real.log_le_log_iff (by exact_mod_cast hn.card_pos) (pow_pos hr _)).mp hlog

end Green38VertexFrequencyPenalty
