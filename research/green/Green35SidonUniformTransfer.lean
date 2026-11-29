import Green35SidonDenseModuli
import Green35SidonIntervalPasting
import Green35SidonDirectLimit

/-! A single dense cyclic budget per requested accuracy suffices for the full
uniform Cilleruelo–Ruzsa–Vinuesa lower bound. -/
namespace Green35SidonCyclic
open Filter Finset Green35Sidon Green35Polynomial Green35SidonRounding
open scoped Topology

private theorem interval_seed {b : ℝ} (bp : 0 < b) (below : b < B) :
    ∃ g n : ℕ, 0 < g ∧ 0 < n ∧ ∃ A ⊆ range n, (∀ z,(fiber A z).card≤g) ∧
      b*(g:ℝ)*n≤(A.card:ℝ)^2 := by
  have inv : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have log : Tendsto (fun j : ℕ => Real.log (j:ℝ)/(j:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have sparse : Tendsto (fun j : ℕ => (j:ℝ)/((j^2:ℕ):ℝ)) atTop (𝓝 0) := by
    apply inv.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    push_cast
    field_simp
  have logs : Tendsto (fun j : ℕ => Real.log ((j^2:ℕ):ℝ)/(j:ℝ)) atTop (𝓝 0) := by
    simpa [Real.log_pow,mul_div_assoc] using log.const_mul 2
  have limit := direct_sparse_limit (g:=fun j=>j) (N:=fun j=>j^2) tendsto_id
    (tendsto_pow_atTop (by decide)) sparse logs
  rw [sigma_eq] at limit
  have good := (tendsto_order.mp limit).1 (Real.sqrt b) (Real.sqrt_lt_sqrt bp.le below)
  obtain ⟨j,hj,jp⟩ := (good.and (eventually_gt_atTop (0:ℕ))).exists
  obtain ⟨A,fit,cap,sz⟩ := extremal_attained j (j^2)
  refine ⟨j,j^2,jp,by positivity,A,fit,cap,?_⟩
  have den : 0 < Real.sqrt ((j:ℝ)*((j^2:ℕ):ℝ)) := by positivity
  have mass := (lt_div_iff₀ den).mp hj
  rw [sz]
  calc b*(j:ℝ)*((j^2:ℕ):ℝ)=(Real.sqrt b*Real.sqrt ((j:ℝ)*((j^2:ℕ):ℝ)))^2 := by
         rw [mul_pow,Real.sq_sqrt bp.le,Real.sq_sqrt (by positivity)];ring
       _ ≤ _ := pow_le_pow_left₀ (by positivity) mass.le 2

private theorem tune {c b : ℝ} (below : c<b) :
    ∃ L : ℕ, 0 < L ∧ c*((L:ℝ)+1)^7≤b*(L:ℝ)^7 := by
  have inv : Tendsto (fun L : ℕ => (L:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun L : ℕ => c*(1+(L:ℝ)⁻¹)^7) atTop (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).add inv).pow 7).const_mul c
  obtain ⟨L,h,lp⟩ := ((lim.eventually_lt_const below).and (eventually_gt_atTop (0:ℕ))).exists
  refine ⟨L,lp,?_⟩
  have nz : (L:ℝ)≠0 := by positivity
  have eq : (1+(L:ℝ)⁻¹)*L=(L:ℝ)+1 := by rw [add_mul,one_mul,inv_mul_cancel₀ nz]
  calc c*((L:ℝ)+1)^7=(c*(1+(L:ℝ)⁻¹)^7)*(L:ℝ)^7 := by rw [mul_assoc,←mul_pow,eq]
       _ ≤ _ := mul_le_mul_of_nonneg_right h.le (by positivity)

private theorem budget_loss {L c b g H n N X a d : ℝ} (hl : 0<L)
    (bc : 0≤b) (gp : 0≤g) (hp : 0≤H) (np : 0≤N) (xp : 0≤X)
    (loss : c*(L+1)^7≤b*L^7) (seed : b*g*n≤a^2)
    (dense : L^6*H*X≤(L+1)^6*d^2) (room : L*N≤(L+1)*n*X) :
    c*(g*H)*N≤(a*d)^2 := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (L+1)^7)).mp
  have e₁ := mul_le_mul_of_nonneg_right loss (mul_nonneg (mul_nonneg gp hp) np)
  have e₂ := mul_le_mul_of_nonneg_left room (show 0≤b*g*H*L^6 by positivity)
  have e₃ := mul_le_mul seed dense (show 0≤L^6*H*X by positivity) (sq_nonneg a)
  nlinarith only [e₁,e₂,mul_le_mul_of_nonneg_left e₃ (show 0≤L+1 by positivity)]

/-- The squared iterated lower bound follows without a prime-gap or fixed-cap
asymptotic hypothesis. All interval lengths beyond the threshold are included. -/
theorem fixed_lower : FixedLower B := by
  intro c cp below
  obtain ⟨b,cb,bb⟩ := exists_between below
  obtain ⟨L,lp,loss⟩ := tune cb
  obtain ⟨H,hp,dense⟩ := dense_moduli lp
  obtain ⟨g,n,gp,np,A,fit,cap,seed⟩ := interval_seed (cp.trans cb) bb
  refine ⟨g*H,Nat.mul_pos gp hp,?_⟩
  obtain ⟨T,seedMod⟩ := eventually_atTop.mp dense
  filter_upwards [eventually_ge_atTop ((max L T)*n)] with N big
  let X := N/n
  have large : max L T≤X := (Nat.le_div_iff_mul_le np).mpr big
  obtain ⟨q,below,_,C,capC,mass⟩ := seedMod X ((le_max_right ..).trans large)
  have target := le_extremal ((paste_range fit C).trans (range_mono (show (q:ℕ)*n≤N from
    (Nat.mul_le_mul_right n below).trans (Nat.div_mul_le_self ..)))) (paste_cap cap capC)
  rw [card_paste] at target
  have room : L*N≤(L+1)*n*X := by
    have bound := Nat.lt_mul_div_succ N np
    have h : L≤X := (le_max_left ..).trans large
    change N<n*(X+1) at bound
    nlinarith only [Nat.mul_le_mul_left L bound.le,Nat.mul_le_mul_left n h]
  have estimate := budget_loss (c:=c) (b:=b) (g:=(g:ℝ)) (H:=(H:ℝ)) (n:=(n:ℝ))
    (N:=(N:ℝ)) (X:=(X:ℝ)) (a:=(A.card:ℝ)) (d:=(C.card:ℝ))
    (by exact_mod_cast lp) (cp.trans cb).le (by positivity) (by positivity) (by positivity)
    (by positivity) loss seed (by exact_mod_cast mass) (by exact_mod_cast room)
  push_cast
  exact estimate.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast target) 2)

#print axioms fixed_lower
end Green35SidonCyclic
