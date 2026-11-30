import Green39RunApproximationCount
import Green39TemplateCatalogueEntropy

/-! # Entropy of a cyclic run approximation at the square-root scale -/

open Real Finset Filter Topology Green39CouponWindowScale

namespace Green39EditEntropyScale

theorem finite_bound {p k R e B M : ℕ} (kp : 4≤k) (top : p<(k+1)^2)
    (rp : R+1≤k^2) (ep : e+1≤k^2) (one : 1≤B) (ratio : k≤B*e)
    (fit : 2*e≤p) (card : M≤p*(R+1)*(2*p^(2*R))*((e+1)*p.choose e)) :
    log (M:ℝ) ≤ (8+6*(R:ℝ)+e)*log k + e*(1+log (4*(B:ℝ))) := by
  have kpos : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have lg : 0≤log (k:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1≤k))
  have B1 : 1≤(B:ℝ) := by exact_mod_cast one
  have blog : 0≤log (4*(B:ℝ)) := log_nonneg (by linarith)
  by_cases mz : M=0
  · simp only [mz,Nat.cast_zero,log_zero]; positivity
  have pe : 0<e := by
    by_contra! h
    have ez : e=0 := by omega
    rw [ez,Nat.mul_zero] at ratio
    omega
  have cp := Nat.choose_pos (by omega : e≤p)
  have p3 : p≤k^3 := by nlinarith only [top,Nat.mul_le_mul_right (k^2) kp,Nat.mul_le_mul_right k kp,kp]
  have p4 : p≤4*k^2 := by nlinarith only [top,Nat.mul_le_mul_right k kp,kp]
  have h₂ : 2≤k := by omega
  have bound : M≤k^(8+3*(2*R))*p.choose e := calc
    _ ≤ _ := card
    _ ≤ k^3*k^2*(k*(k^3)^(2*R))*(k^2*p.choose e) := by gcongr
    _ = _ := by rw [pow_add,pow_mul]; ring
  have kn : (k:ℝ)≠0 := kpos.ne'
  have cn : (p.choose e:ℝ)≠0 := by exact_mod_cast cp.ne'
  have l := log_le_log (show 0<(M:ℝ) by exact_mod_cast Nat.pos_of_ne_zero mz)
    (by exact_mod_cast bound : (M:ℝ)≤(k:ℝ)^(8+3*(2*R))*(p.choose e:ℝ))
  rw [log_mul (pow_ne_zero _ kn) cn,log_pow] at l
  push_cast at l
  have er : 0<(e:ℝ) := by exact_mod_cast pe
  have pr : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have w : (p:ℝ)/e≤4*(B:ℝ)*k := by
    apply (div_le_iff₀ er).mpr
    have a : (p:ℝ)≤4*(k:ℝ)^2 := by exact_mod_cast p4
    have b : (k:ℝ)≤(B:ℝ)*e := by exact_mod_cast ratio
    nlinarith only [a,mul_le_mul_of_nonneg_right b kpos.le]
  have lw := log_le_log (div_pos pr er) w
  rw [log_mul (by positivity : 4*(B:ℝ)≠0) kn] at lw
  have b := Green39BinomialTemplateEntropy.upper pe (by omega : e≤p)
  nlinarith only [l,b,mul_le_mul_of_nonneg_left lw er.le]

theorem rate {R E : ℕ → ℕ} {β x : ℝ} (pos : 0<β) (room : β<x)
    (runs : Tendsto (fun k : ℕ => (R k:ℝ)/k) atTop (𝓝 0))
    (edits : Tendsto (fun k : ℕ => (E k:ℝ)/k) atTop (𝓝 β)) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], p.sqrt=k →
      log ((Green39RunApproximationCount.family (p:=p) (R k) (E k)).card:ℝ) < x*k*log k := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (2/β))
  obtain ⟨C,hC⟩ := exists_nat_gt (β+1)
  have oneB : 1≤(B:ℝ) := (le_max_left _ _).trans hB.le
  have rateB : 2≤(B:ℝ)*β := (div_le_iff₀ pos).mp ((le_max_right _ _).trans hB.le)
  have coeff := ((tendsto_const_nhds.div_atTop (a:=(8:ℝ)) (tendsto_natCast_atTop_atTop (R:=ℝ))).add
      ((tendsto_const_nhds (x:=(6:ℝ))).mul runs)).add edits
  have tail := edits.mul (tendsto_const_nhds.div_atTop (a:=1+log (4*(B:ℝ))) log_top)
  have lim : Tendsto (fun k : ℕ => 8/(k:ℝ)+6*((R k:ℝ)/k)+(E k:ℝ)/k+
      ((E k:ℝ)/k)*((1+log (4*(B:ℝ)))/log k)) atTop (𝓝 β) := by
    simpa only [mul_zero,add_zero,zero_add] using coeff.add tail
  filter_upwards [lim.eventually_lt_const room,runs.eventually_lt_const zero_lt_one,
    edits.eventually_lt_const ((lt_add_one β).trans hC),
    edits.eventually (lt_mem_nhds (half_lt_self pos)),eventually_ge_atTop (2*C+4),
    log_top.eventually_gt_atTop (0:ℝ)] with k bound rsmall esmall elarge big lp
  intro p inst root
  have kp : 4≤k := by omega
  have kr : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have smallR : R k < k := by exact_mod_cast (show (R k:ℝ)<k by simpa using (div_lt_iff₀ kr).mp rsmall)
  have smallE : E k ≤ C*k := by exact_mod_cast ((div_lt_iff₀ kr).mp esmall).le
  have lowE : k≤B*E k := by
    have l := (lt_div_iff₀ kr).mp elarge
    have r : (k:ℝ)≤(B:ℝ)*E k := by
      nlinarith only [mul_le_mul_of_nonneg_right rateB kr.le,
        mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg B)]
    exact_mod_cast r
  have sq : k^2≤p := root ▸ Nat.sqrt_le' p
  have h2 : 2*(E k)≤k^2 := by nlinarith only [smallE,Nat.mul_le_mul_right k big]
  have cut : E k + 1 ≤ k^2 := by nlinarith only [h2,kp,Nat.mul_le_mul_right k kp]
  have rc : R k+1≤k^2 := by nlinarith only [smallR,kp,Nat.mul_le_mul_right k kp]
  have fit := h2.trans sq
  have f := finite_bound kp (root ▸ Nat.lt_succ_sqrt' p) rc cut (by exact_mod_cast oneB)
    lowE fit (Green39RunApproximationCount.count (R k) (E k) fit)
  apply f.trans_lt
  have h := mul_lt_mul_of_pos_right bound (mul_pos kr lp)
  field_simp [kr.ne',lp.ne'] at h ⊢
  nlinarith only [h]

#print axioms rate

#print axioms finite_bound

end Green39EditEntropyScale
