import Green51IncidencePoissonApproximation

/-! # Simultaneous multiplicity laws for menus of incidence systems -/

open scoped Pointwise

open Finset Filter Topology Real
namespace Green51CrossSumProfiles
open scoped Classical

noncomputable def menu_failures {V W I : Type*} [DecidableEq V] (E : Finset V) (Y : Finset W)
    (D : Finset I) (H : I→W→Finset V) (b : ℕ) (lam ε : ℝ) :=
  D.biUnion fun i => away_from_poisson E Y (H i) b lam ε

theorem menu_rate {V W I : ℕ→Type*} [∀ k,DecidableEq (V k)] (E : ∀ k,Finset (V k)) (Y : ∀ k,Finset (W k))
    (D : ∀ k,Finset (I k)) (H : ∀ k,I k→W k→Finset (V k)) (a b c : ℕ→ℕ) {lam K ε : ℝ}
    (hl : 0≤lam) (ep : 0<ε) (kp : 0≤K) (gn : Tendsto (fun k => (E k).card) atTop atTop)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (room : ∀ᶠ k in atTop,a k≤(E k).card ∧ b k≤(E k).card ∧ (Y k).Nonempty)
    (mass : Tendsto (fun k => (a k:ℝ)*b k/(E k).card) atTop (𝓝 lam))
    (cap : ∀ᶠ k in atTop,(b k:ℝ)*c k≤K*(Y k).card)
    (data : ∀ᶠ k in atTop,∀ i∈D k,(∀ y∈Y k,H k i y⊆E k ∧ (H k i y).card=a k) ∧
      ∀ x∈E k,(column (Y k) (H k i) x).card≤c k) :
    ∃ C γ : ℝ,0<C ∧ 0<γ ∧ ∀ᶠ k in atTop,
      ((menu_failures (E k) (Y k) (D k) (H k) (b k) lam ε).card:ℝ)/((E k).card.choose (b k):ℝ)≤
        (D k).card*C*exp (-γ*b k) := by
  classical
  obtain ⟨h,τ,tp,eps,tot,approx⟩ := approximation_parameters ep (fun k => (E k).card) a b gn ga gb
    (room.mono fun _ h => ⟨h.1,h.2.1⟩) mass
  obtain ⟨η,hp,tilt,error⟩ := usable_tilt kp tp
  refine ⟨2*((h:ℝ)+1),η*τ/2,by positivity,by positivity,?_⟩
  filter_upwards [room,cap,data,approx] with k room cap data approx
  let d : ℝ := (E k).card.choose (b k)
  let Z := fun i => away_from_poisson (E k) (Y k) (H k i) (b k) lam ε
  have one (i : I k) (hi : i∈D k) : ((Z i).card:ℝ)/d≤2*h*exp (-(η*τ/2)*b k) :=
    variation_tail _ _ _ room.2.2 room.2.1 approx.1 (data i hi).1 (data i hi).2 hl cap kp hp.le tilt error tp eps tot approx.2
  have total : (((D k).biUnion Z).card:ℝ)≤∑ i∈D k,((Z i).card:ℝ) := by exact_mod_cast card_biUnion_le ..
  calc _ ≤ _ := div_le_div_of_nonneg_right total (show 0≤d by dsimp [d];positivity)
       _ = _ := sum_div ..
       _ ≤ ∑ _i∈D k,2*h*exp (-(η*τ/2)*b k) := sum_le_sum one
       _ ≤ _ := by
         rw [sum_const,nsmul_eq_mul,←mul_assoc]
         apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         linarith

theorem subexponential_rate (b m : ℕ→ℕ) (gb : Tendsto b atTop atTop)
    (entropy : Tendsto (fun k => log ((m k:ℝ)+1)/b k) atTop (𝓝 0)) {γ C : ℝ} (gp : 0<γ) (cp : 0≤C) :
    Tendsto (fun k => (m k:ℝ)*C*exp (-γ*b k)) atTop (𝓝 0) := by
  have grow := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp gb
  have die := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos (show 0<γ/2 by positivity)).mpr grow)
  have hi := tendsto_const_nhds (x:=C) |>.mul die
  rw [mul_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · exact Eventually.of_forall fun k => by positivity
  filter_upwards [entropy.eventually_lt_const (show 0<γ/2 by positivity),(tendsto_atTop.mp gb) 1] with k bound big
  have bp : (0:ℝ)<b k := by exact_mod_cast (show 0<b k by omega)
  have h := (div_lt_iff₀ bp).mp bound
  have expb := (exp_le_exp.mpr h.le)
  rw [exp_log (by positivity)] at expb
  have size : (m k:ℝ)≤exp (γ/2*b k) := by linarith
  change _≤C*exp (-(γ/2*(b k:ℝ)))
  calc _ = C*((m k:ℝ)*exp (-γ*b k)) := by ring
       _ ≤ C*(exp (γ/2*b k)*exp (-γ*b k)) := by gcongr
       _ = _ := by rw [←exp_add];congr 2;ring

theorem menu_limit (b m : ℕ→ℕ) (gb : Tendsto b atTop atTop)
    (entropy : Tendsto (fun k => log ((m k:ℝ)+1)/b k) atTop (𝓝 0)) (f : ℕ→ℝ)
    (pos : ∀ k,0≤f k) (rate : ∃ C γ : ℝ,0<C ∧ 0<γ ∧ ∀ᶠ k in atTop,f k≤(m k:ℝ)*C*exp (-γ*b k)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,γ,cp,gp,hi⟩ := rate
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (subexponential_rate b m gb entropy gp cp.le) (Eventually.of_forall pos) hi

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.menu_failures
#print axioms Green51CrossSumProfiles.menu_rate
#print axioms Green51CrossSumProfiles.subexponential_rate
#print axioms Green51CrossSumProfiles.menu_limit
