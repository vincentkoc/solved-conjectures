import ThetaLCMConductorLoss

/-! Sharp asymptotic for the full variance omitted by the lcm of the first Y integers. -/
namespace Arxiv.«2501.03234».ThetaLCMPredictionLimit
open Finset Filter Topology Real ThetaDisjointPrimeCofactors ThetaPrimeDivisibleMass ThetaPrimeMultipleTails
open ThetaLogTailWindow ThetaAllConductorEnergy ThetaConductorTailMeanTransfer ThetaNaturalPrimeMeans
noncomputable section

def scale (Y : ℕ) := (Y:ℝ)*log Y

theorem scale_pos {Y : ℕ} (h : 1<Y) : 0<scale Y := mul_pos (Nat.cast_pos.mpr (by omega)) (log_pos (by exact_mod_cast h))

theorem negligible {a E : ℝ} (ha : 0<a) :
    Tendsto (fun Y : ℕ => scale Y*(E/(Y:ℝ)^(1+a))) atTop (𝓝 0) := by
  have L := ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul E
  rw [mul_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h := Nat.cast_pos (α:=ℝ).mpr hn
  change E*(log n/(n:ℝ)^a)=scale n*(E/(n:ℝ)^(1+a))
  rw [scale,rpow_add h,rpow_one];field_simp

theorem remove_first {f : ℕ → ℝ} (hf : ∀ n,0 ≤ f n) (S : Summable f)
    (B : ℝ) (hB : ∀ n,0<n → f n ≤ B/(n:ℝ)^2) {J : ℝ}
    (H : Tendsto (fun Y : ℕ => scale Y*total f Y) atTop (𝓝 J)) :
    Tendsto (fun Y : ℕ => scale Y*total f (Y+1)) atTop (𝓝 J) := by
  have n₀ := negligible (E:=B) (a:=1) (by norm_num)
  have Z : Tendsto (fun Y : ℕ => scale Y*f Y) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds n₀ ?_ ?_
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with Y hY;exact mul_nonneg (scale_pos hY).le (hf Y)
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with Y hY
      simpa only [one_add_one_eq_two,rpow_two] using mul_le_mul_of_nonneg_left (hB Y (by omega)) (scale_pos hY).le
  have T := H.sub Z
  rw [sub_zero] at T
  apply T.congr (fun Y => ?_)
  have ss := (summable_nat_add_iff Y).mpr S
  have e := ss.tsum_eq_zero_add
  change (∑' i : ℕ,f (i+Y))=f (0+Y)+∑' i : ℕ,f ((i+1)+Y) at e
  have er : total f Y=f Y+total f (Y+1) := by
    rw [shifted S,shifted S];simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.zero_add,Nat.add_zero] using e
  change scale Y*total f Y-scale Y*f Y=_
  rw [er];ring

theorem nondivides {p Y : ℕ} (hp : p.Prime) (hy : Y<p) : ¬p∣Nat.lcmUpto Y := by
  intro h
  have v := Nat.mem_primeFactors.mpr ⟨hp,h,Nat.lcmUpto_ne_zero Y⟩
  rw [Nat.primeFactors_lcmUpto] at v
  exact (not_le.mpr hy) (Nat.mem_primesLE.mp v).1

theorem lower (hAP : ProgressionMangoldt) (D : ℕ) {Y : ℕ} (hd : D ≤ Y) :
    total (atPrimes (captured D)) (Y+1) ≤ missing (Nat.lcmUpto Y) := by
  classical
  have nn (p : ℕ) : 0 ≤ captured D p := sum_nonneg (fun n _ => energy_nonneg _)
  have S := (transfer hAP nn (fixed D)).1
  apply le_of_tendsto' (ThetaLogTailWindow.summable S (Y+1)).hasSum
  intro s
  let t := s.filter (fun p => p.Prime ∧ Y<p)
  have e : (∑ p∈s,cut (atPrimes (captured D)) (Y+1) p)=∑ p∈t,captured D p := by
    dsimp only [t];rw [sum_filter];apply sum_congr rfl;intro p _
    by_cases hp : p.Prime <;> by_cases hy : Y<p <;> simp [cut,atPrimes,ThetaSelectedPrimeReciprocal.selected,hp,hy]
  rw [e]
  exact finite t (fun p hp => ⟨(mem_filter.mp hp).2.1,hd.trans_lt (mem_filter.mp hp).2.2,nondivides (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2⟩)

theorem original (hAP : ProgressionMangoldt) :
    Tendsto (fun Y : ℕ => scale Y*missing (Nat.lcmUpto Y)) atTop (𝓝 constantSum) := by
  obtain ⟨E,_,U⟩ := ThetaLCMConductorLoss.upper hAP
  obtain ⟨B,_,hb⟩ := ThetaSmallMissingPowerMass.multiple_majorant
  have S := ThetaPrimeMultipleTails.original hAP
  have bnd (D p : ℕ) (hp : 0<p) : captured D p ≤ multipleMass p := (finite_mass hp).sum_le_tsum _ (fun _ _ => energy_nonneg _)
  have cap (f : ℕ → ℝ) (hf : ∀ p,0<p → f p ≤ multipleMass p) : ∀ p,0<p → atPrimes f p ≤ B/(p:ℝ)^2 := by
    intro p hp;by_cases pr : p.Prime
    · simpa [atPrimes,ThetaSelectedPrimeReciprocal.selected,pr] using (hf p hp).trans (hb p hp)
    · simp [atPrimes,ThetaSelectedPrimeReciprocal.selected,pr,show 0 ≤ B/(p:ℝ)^2 from (tsum_nonneg (fun _ => energy_nonneg _)).trans (hb p hp)]
  have nonneg (f : ℕ → ℝ) (hf : ∀ n,0 ≤ f n) (n : ℕ) : 0 ≤ atPrimes f n := by
    simp only [atPrimes,ThetaSelectedPrimeReciprocal.selected];split <;> simp [hf]
  have T := remove_first (nonneg _ (fun n => tsum_nonneg (fun _ => energy_nonneg _))) S.1 B (cap _ (fun _ _ => le_rfl)) S.2
  have Z := negligible (E:=E) (a:=1/4) (by norm_num)
  have Z' : Tendsto (fun Y : ℕ => scale Y*(E/(Y:ℝ)^(5/4:ℝ))) atTop (𝓝 0) := by convert Z using 1;norm_num
  have V := T.add Z'
  rw [add_zero] at V
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨D,hD⟩ := (section_limit.eventually_const_lt hx).exists
    have nn (p : ℕ) : 0 ≤ captured D p := sum_nonneg (fun _ _ => energy_nonneg _)
    have P := transfer hAP nn (fixed D)
    have G := remove_first (nonneg _ nn) P.1 B (cap _ (bnd D)) P.2
    filter_upwards [G.eventually_const_lt hD,eventually_ge_atTop D,eventually_gt_atTop (1:ℕ)] with Y h hY y
    exact h.trans_le (mul_le_mul_of_nonneg_left (lower hAP D hY) (scale_pos y).le)
  · intro x hx
    filter_upwards [V.eventually_lt_const hx,eventually_gt_atTop (1:ℕ)] with Y h y
    exact ((mul_le_mul_of_nonneg_left (U Y (by omega)) (scale_pos y).le).trans_eq (mul_add ..)).trans_lt h

#print axioms remove_first
#print axioms lower
#print axioms original
end
end Arxiv.«2501.03234».ThetaLCMPredictionLimit
