import Erdos478DensePeriodInterval
import Mathlib.NumberTheory.Chebyshev

/-! Many full-deficit primes simultaneously realise a prescribed modulus
and every short order, at a scale linear in log log X / log log log X. -/
namespace Erdos478.CyclotomicWitness
open Real Filter Finset
open scoped Classical Topology
noncomputable section

theorem joint_period_bound {s : ℝ} (hs : 0≤ s) (h : ℕ) (hh : (h:ℝ)≤exp s) :
    ((h*Nat.lcmUpto ⌊2*s⌋₊:ℕ):ℝ) ≤ exp (16*s) := by
  let k := ⌊2*s⌋₊
  have bound := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg k)
  rw [Chebyshev.psi_eq_log_lcmUpto] at bound
  have pos : 0<(Nat.lcmUpto k:ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos k)
  have sz : (k:ℝ)≤2*s := Nat.floor_le (by positivity)
  have lo : log 4≤3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have linear : log (Nat.lcmUpto k)≤14*s := by
    apply bound.trans
    nlinarith only [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg k),sz]
  have lc := (exp_log pos).symm.le.trans (exp_le_exp.mpr linear)
  push_cast
  change (h:ℝ)*(Nat.lcmUpto k:ℝ)≤_
  calc _ ≤ exp s*exp (14*s) := mul_le_mul hh lc pos.le (exp_pos s).le
       _ ≤ exp (16*s) := by rw [←exp_add];apply exp_le_exp.mpr;linarith

theorem abundant_prescribed_periods {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ,0 < c ∧ ∀ᶠ X : ℕ in atTop, let T := log (log X)
      0 < T ∧ 0 < log T ∧ ∀ h : ℕ, 0 < h → (h:ℝ) ≤ exp (c*T/log T) →
        exp (exp (c*T/log T)) ≤ (((range (X+1)).filter fun p ↦ p.Prime ∧ h∣p-1 ∧
          (∀ j : ℕ, 0 < j → (j:ℝ) ≤ c*T/log T → 2*j∣p-1) ∧
          4*T ≤ (p-1-((Ico 1 p).image (fun j ↦ j.factorial%p)).card : ℕ)*
            (log T-log (log T)+log 16-3+ε)).card : ℝ) := by
  obtain ⟨γ,gp,th⟩ := uniform_class_one hε
  let c := γ/16
  have cp : 0<c := by dsimp [c];positivity
  refine ⟨c,cp,?_⟩
  filter_upwards [th] with X all
  let T := log (log X)
  obtain ⟨tp,lp,forAll⟩ := all
  change 0<T at tp
  change 0<log T at lp
  let s := c*T/log T
  have sp : 0<s := by dsimp [s];positivity
  have bridge : 16*s=γ*T/log T := by dsimp [s,c];ring
  refine ⟨tp,lp,?_⟩
  intro h hp hh
  let H := h*Nat.lcmUpto ⌊2*s⌋₊
  have Hpos : 0<H := Nat.mul_pos hp (Nat.lcmUpto_pos _)
  have rangeH : (H:ℝ)≤exp (γ*T/log T) := bridge ▸ joint_period_bound sp.le h hh
  have bound := forAll H Hpos rangeH
  change exp (exp s)≤_
  apply (exp_le_exp.mpr (exp_le_exp.mpr (by linarith only [bridge,sp] : s≤γ*T/log T))).trans (bound.trans ?_)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro p hit
  obtain ⟨ran,prime,cls,large⟩ := mem_filter.mp hit
  refine mem_filter.mpr ⟨ran,prime,(dvd_mul_right h _).trans cls,?_,large⟩
  intro j jp jle
  have left : 2*j∈Icc 1 ⌊2*s⌋₊ := mem_Icc.mpr ⟨by omega,Nat.le_floor (by push_cast;linarith only [jle])⟩
  have dj : 2*j∣Nat.lcmUpto ⌊2*s⌋₊ := Finset.dvd_lcm left
  exact (dvd_mul_of_dvd_right dj h).trans cls


theorem transfer_scale {t u A D : ℝ} (ht : 0 < t) (hu : t≤u)
    (hl : 1≤log t) (ha : 1≤log t-log (log t)+A) (hd : 0≤D)
    (hw : 4*u≤D*(log u-log (log u)+A)) :
    t/log t ≤ u/log u ∧ 4*t≤D*(log t-log (log t)+A) := by
  have up := ht.trans_le hu
  have logle := log_le_log ht hu
  have lt' : 0<log t := by linarith
  have lu' := lt'.trans_le logle
  have nested := log_le_log lt' logle
  have inc := log_le_sub_one_of_pos (div_pos up ht)
  rw [log_div up.ne' ht.ne'] at inc
  have ti : t*(log u-log t)≤u-t := by
    have a : (log u-log t+1)*t≤u := (le_div_iff₀ ht).mp (by linarith only [inc])
    linarith only [a]
  constructor
  · apply (div_le_div_iff₀ lt' lu').mpr
    nlinarith only [ti,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]
  · have ta : t*(log u-log (log u)+A)≤u*(log t-log (log t)+A) := by
      nlinarith only [ti,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left nested ht.le]
    have scaled : u*(4*t)≤u*(D*(log t-log (log t)+A)) := by
      nlinarith only [mul_le_mul_of_nonneg_left ta hd,mul_le_mul_of_nonneg_left hw ht.le]
    exact le_of_mul_le_mul_left scaled up

theorem frequently_prescribed_periods {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ h : ℕ, 0<h →
      ∃ᶠ p : ℕ in atTop ⊓ principal {p : ℕ | p.Prime}, let T := log (log p)
        0<log T ∧ h∣p-1 ∧ (∀ j : ℕ, 0<j → (j:ℝ)≤c*T/log T → 2*j∣p-1) ∧
        4*T≤(p-1-((Ico 1 p).image (fun j ↦ j.factorial%p)).card : ℕ)*
          (log T-log (log T)+log 16-3+ε) := by
  obtain ⟨c,cp,all⟩ := abundant_prescribed_periods hε
  refine ⟨c,cp,?_⟩
  intro h hp
  apply frequently_inf_principal.mpr
  apply frequently_atTop'.mpr
  intro N
  let A := log 16-3+ε
  have tends : Tendsto (fun X : ℕ ↦ log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have below (x : ℝ) : x≤exp x := by linarith only [add_one_le_exp x]
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((tends.eventually_gt_atTop 0).and
    ((tendsto_log_atTop.comp tends).eventually_ge_atTop (max 1 (2*(1-A)))))
  let B := max (max L N) h+2
  have bn : 0<(B:ℝ) := Nat.cast_pos.mpr (by dsimp [B];omega)
  have eventual := (isLittleO_log_id_atTop.bound (div_pos cp bn)).filter_mono
    (show Filter.map (fun X : ℕ ↦ log (log X)) atTop≤atTop from tends)
  obtain ⟨X,ev,sm⟩ := (all.and (show ∀ᶠ X : ℕ in atTop,
    ‖log (log (log X))‖≤c/(B:ℝ)*‖id (log (log X))‖ from eventual)).exists
  let U := log (log X)
  obtain ⟨up,lu,w⟩ := ev
  change 0<U at up
  change 0<log U at lu
  change ‖log U‖≤c/(B:ℝ)*‖U‖ at sm
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos lu,abs_of_pos up] at sm
  have sc : (B:ℝ)≤c*U/log U := by
    apply (le_div_iff₀ lu).mpr
    calc _ ≤ (c/(B:ℝ)*U)*B := by nlinarith only [mul_le_mul_of_nonneg_right sm bn.le]
         _ = _ := by field_simp
  have E := sc.trans (below _)
  have hb : (h:ℝ)≤exp (c*U/log U) := (show (h:ℝ)≤(B:ℝ) by exact_mod_cast (by dsimp [B];omega : h≤B)).trans E
  have count := w h hp hb
  let S := (range (X+1)).filter fun p ↦ p.Prime ∧ h∣p-1 ∧
    (∀ j : ℕ, 0<j → (j:ℝ)≤c*U/log U → 2*j∣p-1) ∧ 4*U≤(deficit p:ℝ)*(log U-log (log U)+A)
  have norm (v : ℝ) : v+log 16-3+ε=v+A := by dsimp [A];ring
  simp only [norm] at count
  change _≤(S.card:ℝ) at count
  have big : B≤S.card := by exact_mod_cast E.trans ((below _).trans count)
  have pick : ∃ p∈S,max L N<p := by
    by_contra! no
    have ss : S⊆range (max L N+1) := fun p ip ↦ mem_range.mpr (by have := no p ip;omega)
    have card := card_le_card ss
    rw [card_range] at card
    dsimp [B] at big
    omega
  obtain ⟨p,ip,large⟩ := pick
  obtain ⟨ran,prime,cls,ords,ineq⟩ := mem_filter.mp ip
  have px : p≤X := by have := mem_range.mp ran;omega
  let T := log (log p)
  obtain ⟨tp,siz⟩ := hL p ((le_max_left ..).trans large.le)
  change 0<T at tp
  change max 1 (2*(1-A))≤log T at siz
  have lt : 1≤log T := (le_max_left ..).trans siz
  have lp : 0<log T := zero_lt_one.trans_le lt
  have half : log (log T)≤log T/2 := by
    have he := log_le_sub_one_of_pos (half_pos lp)
    rw [log_div lp.ne' (by norm_num)] at he
    linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lpp : 0<log (p:ℝ) := log_pos (by exact_mod_cast prime.one_lt)
  have tu : T≤U := log_le_log lpp (log_le_log (Nat.cast_pos.mpr prime.pos) (Nat.cast_le.mpr px))
  have ⟨mono,defi⟩ := transfer_scale tp tu lt (by linarith only [half,(le_max_right ..).trans siz])
    (Nat.cast_nonneg (deficit p)) ineq
  refine ⟨p,(le_max_right ..).trans_lt large,prime,lp,cls,?_,by simpa only [norm,deficit] using defi⟩
  intro j jp small
  apply ords j jp (small.trans ?_)
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left mono cp.le

#print axioms abundant_prescribed_periods
#print axioms frequently_prescribed_periods
end
end Erdos478.CyclotomicWitness
