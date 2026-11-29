import CunninghamPolylogConcentration

/-! Compare seed-dependent heights and centering with one sample endpoint. -/
namespace CunninghamChain.OrbitConcentration
open Finset Filter Real Topology PrivateFactors
open scoped Classical
noncomputable section

def intrinsicHeight (A p : ℕ) := ⌊(loglogN p)^A⌋₊

def exceptionalSeed (A : ℕ) (s : ℝ) (p : ℕ) :=
  p∈outliers p (intrinsicHeight A p) ((loglogN p)^s)

theorem shift_outlier {p x u v : ℕ} (px : p≤x) (uv : u≤v) {W w : ℝ}
    (l : loglogN p-w≤ loglogN x-W) (h : loglogN x+W≤ loglogN p+w)
    (bad : p∈outliers p u w) : p∈outliers x v W := by
  have extP : p∈p.primesLE → p∈x.primesLE := fun hp => Nat.mem_primesLE.mpr ⟨px,(Nat.mem_primesLE.mp hp).2⟩
  rcases mem_union.mp bad with low | high
  · apply mem_union_left
    simp only [deficient,mem_filter] at low ⊢
    obtain ⟨pr,b,i,hi,hm⟩ := low
    have ineq : privatePrimes p v b i⊆privatePrimes p u b i := by
      intro q hq
      simp only [privatePrimes,mem_filter] at hq ⊢
      obtain ⟨d,nq,all⟩ := hq
      exact ⟨d,nq,fun c j hj sep => all c j (Icc_subset_Icc_right uv hj) sep⟩
    exact ⟨extP pr,b,i,Icc_subset_Icc_right uv hi,
      (Nat.cast_le.mpr (card_le_card ineq)).trans_lt (hm.trans_le l)⟩
  · apply mem_union_right
    simp only [surplus,mem_filter] at high ⊢
    obtain ⟨pr,b,i,hi,hm⟩ := high
    exact ⟨extP pr,b,i,Icc_subset_Icc_right uv hi,h.trans_lt hm⟩

theorem intrinsic_block (A : ℕ) {s t : ℝ} (tp : 0<t) (st : t<s) :
    ∀ᶠ x : ℕ in atTop,∀ p : ℕ, p≤x → x≤p^2 → exceptionalSeed A s p →
      p∈outliers x (intrinsicHeight A x) ((loglogN x)^t) := by
  let L := loglogN
  have rtop := (tendsto_rpow_atTop (sub_pos.mpr st)).comp loglog_top
  have ttop := (tendsto_rpow_atTop tp).comp loglog_top
  filter_upwards [loglog_top.eventually_ge_atTop (2+2*log 2),rtop.eventually_ge_atTop (2*2^s),
    ttop.eventually_ge_atTop (log 2),eventually_ge_atTop 5] with x high ratio big hx
  intro p px xp bad
  have p2 : 1<p := by by_contra! no;have := Nat.pow_le_pow_left no 2;omega
  have pp : 1<(p:ℝ) := by exact_mod_cast p2
  have xx : 1<(x:ℝ) := by exact_mod_cast (p2.trans_le px)
  have lp := log_pos pp
  have xp' : (x:ℝ)≤(p:ℝ)^2 := by exact_mod_cast xp
  have lo := log_le_log (log_pos xx) (log_le_log (by linarith : 0<(x:ℝ)) xp')
  rw [log_pow,log_mul (by norm_num) lp.ne'] at lo
  change L x≤ log 2+L p at lo
  have high' : 2+2*log 2 ≤ L x := high
  have mon : L p≤L x := log_le_log lp (log_le_log (by linarith) (by exact_mod_cast px))
  have xpos : 0<L x := by linarith [log_pos (by norm_num : (1:ℝ)<2)]
  have ppos : 0<L p := by linarith [log_pos (by norm_num : (1:ℝ)<2)]
  have half : L x/2≤L p := by linarith
  have w := rpow_le_rpow (by positivity : 0≤L x/2) half (tp.trans st).le
  rw [div_rpow xpos.le (by norm_num)] at w
  have ratio' : 2*2^s ≤ (L x)^(s-t) := ratio
  have mul := mul_le_mul_of_nonneg_right ratio' (rpow_pos_of_pos xpos t).le
  rw [←rpow_add xpos,sub_add_cancel] at mul
  have ws : 2*(L x)^t ≤ (L p)^s := by
    apply le_trans _ w
    apply (le_div_iff₀ (rpow_pos_of_pos (by norm_num) s)).mpr
    linarith only [mul]
  have big' : log 2≤(L x)^t := big
  apply shift_outlier px (Nat.floor_le_floor (pow_le_pow_left₀ ppos.le mon A)) _ _ bad
  · change L p-(L p)^s ≤ L x-(L x)^t
    linarith [rpow_pos_of_pos xpos t]
  · change L x+(L x)^t ≤ L p+(L p)^s
    linarith

#print axioms intrinsic_block
end
end CunninghamChain.OrbitConcentration
