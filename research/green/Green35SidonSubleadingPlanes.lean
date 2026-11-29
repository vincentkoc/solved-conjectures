import Green35SidonPlantedParabolas
import Green35SidonDigitPrefixes

/-! Subleading error for all sufficiently large numbers of parabolas. -/
namespace Green35SidonParabolas
open Filter Green35SidonSignedDigits
open scoped Topology

/-- An explicit cap for every prefix length `k` of the `d`-digit construction. -/
theorem prefix_planes {k d : ℕ} (hk : 0 < k) (fits : k≤16^d) :
    ∃ N : ℕ, ∀ p [Fact p.Prime], N≤p → ∃ A : Finset (ZMod p×ZMod p),
      A.card=1+k*(p-1) ∧ ∀ z,(ordered A z).card≤k^2+8*62^d := by
  obtain ⟨e,sgn,_,_,both⟩ := prefix_signs d
  have bound := prefix_test fits e (both k k)
  simpa only [pow_two] using (prime_plane_of_test (C:=8*62^d) hk _ (fun i => sgn (Fin.castLE fits i))
    (by simpa using bound))

/-- For every positive error coefficient, all large `k` admit `k(p-1)+1` points
with ordered cap at most `k²+ε k sqrt(k)` in every sufficiently large prime plane. -/
theorem subleading_planes (ε : ℝ) (ep : 0 < ε) : ∃ K : ℕ, ∀ k≥K, ∃ N : ℕ,
    ∀ p [Fact p.Prime], N≤p → ∃ A : Finset (ZMod p×ZMod p),
      A.card=1+k*(p-1) ∧ ∀ z,((ordered A z).card:ℝ) ≤ (k:ℝ)^2+ε*(k:ℝ)*Real.sqrt k := by
  have geom : Tendsto (fun d : ℕ => (496:ℝ)*(62/64)^d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(62/64:ℝ))
      (by norm_num : (62/64:ℝ)<1)).const_mul 496
  obtain ⟨D,small⟩ := eventually_atTop.mp (geom.eventually_lt_const ep)
  refine ⟨16^D,?_⟩
  intro k large
  let d := Nat.log 16 k
  have hk : 0 < k := lt_of_lt_of_le (by positivity) large
  have dl : D≤d := Nat.le_log_of_pow_le (by decide) large
  have fits : k≤16^(d+1) := (Nat.lt_pow_succ_log_self (by decide : 1<16) k).le
  obtain ⟨N,planes⟩ := prefix_planes hk fits
  refine ⟨N,?_⟩
  intro p inst np
  obtain ⟨A,size,cap⟩ := planes p np
  refine ⟨A,size,?_⟩
  intro z
  have pow_le : (16:ℝ)^d≤k := by exact_mod_cast Nat.pow_log_le_self 16 hk.ne'
  have root : (4:ℝ)^d≤Real.sqrt k := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [pow_two,←mul_pow,show (4:ℝ)*4=16 by norm_num]
    exact pow_le
  have main : (64:ℝ)^d≤(k:ℝ)*Real.sqrt k := by
    calc (64:ℝ)^d=(16:ℝ)^d*4^d := by rw [←mul_pow];norm_num
         _ ≤ _ := mul_le_mul pow_le root (by positivity) (by positivity)
  have loss : (8:ℝ)*62^(d+1)≤ε*((k:ℝ)*Real.sqrt k) := by
    calc (8:ℝ)*62^(d+1)=(496*(62/64)^d)*(64:ℝ)^d := by
           rw [div_pow,pow_succ]
           field_simp
           ring
         _ ≤ _ := mul_le_mul (small d dl).le main (by positivity) ep.le
  have finiteCap : ((ordered A z).card:ℝ)≤(k:ℝ)^2+8*62^(d+1) := by exact_mod_cast cap z
  linarith only [loss,finiteCap]

#print axioms prefix_planes
#print axioms subleading_planes
end Green35SidonParabolas
