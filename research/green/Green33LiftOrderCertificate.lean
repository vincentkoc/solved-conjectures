import Green33ApproximateCovers

/-! Pass an explicit linear cost on square fibers to the cyclic order
constant. The finite hypothesis retains the actual moduli of the lifts. -/
namespace Green33AnchoredRepair
open Finset Filter Green33MaximalOrders
open scoped Pointwise Topology

theorem lift_certificate {M : ℕ+} (s C : ℕ) (hs : 0<s) (hC : 0<C) (c : ℝ) (hc : 0<c)
    (H : ∀ l : ℕ, let Q:=s*l+1
      ∃ N:ℕ+,N.val=Q^2*M.val ∧ ∃ B:Finset (ZMod N),B+B=univ ∧
        (B.card:ℝ)≤c*(Q:ℝ)+(C:ℝ)) : (M:ℝ)≤orderConstant*c^2 := by
  let Q (l : ℕ) := s*l+1
  let K (l : ℕ) := ⌈c*(Q l : ℝ)⌉₊+C
  have hQ : Tendsto Q atTop atTop := tendsto_atTop_mono
    (fun l => show l ≤ Q l by dsimp [Q]; nlinarith [Nat.mul_le_mul_right l hs]) tendsto_id
  have hQr : Tendsto (fun l => (Q l : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hQ
  have hK : Tendsto K atTop atTop := (tendsto_add_atTop_nat C).comp
    (tendsto_nat_ceil_atTop.comp (hQr.const_mul_atTop hc))
  have hscale : Tendsto (fun l => (K l : ℝ)/(Q l : ℝ)) atTop (𝓝 c) := by
    have h := ((tendsto_nat_ceil_mul_div_atTop hc.le).comp hQr).add
      ((tendsto_const_nhds (x := (C : ℝ))).div_atTop hQr)
    simpa [K,add_div,Function.comp_def] using h
  apply ge_of_tendsto (((budget_limits false).comp hK).mul (hscale.pow 2))
  filter_upwards with l
  obtain ⟨N,hN,B,hB,hsize⟩ := H l
  have hsize' : (B.card : ℝ) ≤ c*(Q l : ℝ)+(C : ℝ) := hsize
  have hk : B.card ≤ K l := by
    have : (B.card : ℝ) ≤ (⌈c*(Q l : ℝ)⌉₊ : ℝ)+(C : ℝ) :=
      hsize'.trans (add_le_add_left (Nat.le_ceil _) _)
    exact_mod_cast this
  have hmax := le_maxOrder hk (covers_false_iff.mpr hB)
  have hn : (Q l : ℝ)^2*(M : ℝ) ≤ (maxOrder false (K l) : ℝ) := by
    rw [hN] at hmax
    exact_mod_cast hmax
  have hq : 0 < (Q l : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hkp : 0 < (K l : ℝ) := by
    have hp : 0 < K l := Nat.add_pos_right _ hC
    exact_mod_cast hp
  change (M : ℝ) ≤ (maxOrder false (K l) : ℝ)/(K l : ℝ)^2*((K l : ℝ)/(Q l : ℝ))^2
  field_simp [hq.ne',hkp.ne']
  nlinarith

#print axioms lift_certificate
end Green33AnchoredRepair
