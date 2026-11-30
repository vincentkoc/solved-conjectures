import Green60ProjectedPrimeMass

/-! # Multiplicity in terms of the root-sum window alone -/

namespace Green60ShortCircleMultiplicity

open Finset Filter Real Green60ProjectedPrimeMass Green60CircleLargerSieve
open Green60NormalizedCircleFibre Green60CircleRootSums Arxiv.«2211.10788».HosoyaLargerSieve

theorem uniform {β : ℝ} (hb : 2/3<β) :
    ∃ C : ℝ, 0<C ∧ ∀ (N h : ℕ), 0<N → ∀ A⊆Icc N (N+h), ∀ s : ℕ,
      ((pairs A s).card:ℝ) ≤ C*(window N h:ℝ)^β := by
  have bp : 0<β := by linarith
  have inv : 1/β<3/2 := (div_lt_iff₀ bp).mpr (by linarith)
  obtain ⟨α,low,high⟩ := exists_between inv
  obtain ⟨q0,cut⟩ := eventually_atTop.mp (mass_lower high)
  have delta := sub_pos.mpr low
  refine ⟨((q0:ℝ)+5)/(α-1/β),by positivity,?_⟩
  intro N h pos A inside s
  let X := window N h
  let Q := max q0 ⌈(X:ℝ)^β⌉₊+2
  have X1 : 1≤X := by simp [X,window]
  have x : (1:ℝ)≤X := by exact_mod_cast X1
  have xp : (0:ℝ)<X := lt_of_lt_of_le zero_lt_one x
  have pow1 : (1:ℝ)≤(X:ℝ)^β := one_le_rpow x bp.le
  have q0le : q0≤Q := by dsimp only [Q]; omega
  have q2 : 1<Q := by dsimp only [Q]; omega
  have qlog : 0<log Q := log_pos (by exact_mod_cast q2)
  have size : (X:ℝ)^β ≤ (Q:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(X:ℝ)^β⌉₊≤Q by dsimp only [Q]; omega))
  have xlog : log X≤(1/β)*log Q := by
    have hle := log_le_log (rpow_pos_of_pos xp β) size
    rw [log_rpow xp] at hle
    field_simp
    linarith
  let m : ℝ := (pairs A s).card
  have mass := (le_div_iff₀ qlog).mp (cut Q q0le)
  have cost := primeLogSum_bound Q
  push_cast at cost
  have sieve := finite_sieve (s := s) pos inside Q
  change m^2*testMass cap Q ≤ m^2*log X+m*primeLogSum Q at sieve
  have npos : 0 ≤ m := by dsimp [m]; positivity
  have mcap : m*(α-1/β)≤(Q:ℝ)+1 := by
    rcases npos.eq_or_lt with eq|p
    · rw [←eq,zero_mul]; positivity
    · have a := mul_le_mul_of_nonneg_left mass (sq_nonneg m)
      have b := mul_le_mul_of_nonneg_left xlog (sq_nonneg m)
      have c := mul_le_mul_of_nonneg_left cost npos
      apply le_of_mul_le_mul_right (a := m*log Q) _ (mul_pos p qlog)
      nlinarith only [a,b,c,sieve]
  have scale : (Q:ℝ)+1≤((q0:ℝ)+5)*(X:ℝ)^β := by
    have ch : (⌈(X:ℝ)^β⌉₊:ℝ) < (X:ℝ)^β+1 := Nat.ceil_lt_add_one (by positivity)
    have up : Q ≤ q0+⌈(X:ℝ)^β⌉₊+2 := by dsimp only [Q]; omega
    have ur : (Q:ℝ) ≤ (q0:ℝ)+⌈(X:ℝ)^β⌉₊+2 := by exact_mod_cast up
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q0) (sub_nonneg.mpr pow1)]
  change m≤_
  calc
    m ≤ (((q0:ℝ)+5)*(X:ℝ)^β)/(α-1/β) := (le_div_iff₀ delta).mpr (mcap.trans scale)
    _ = _ := by ring

end Green60ShortCircleMultiplicity

#print axioms Green60ShortCircleMultiplicity.uniform
