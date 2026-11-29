import Green35SidonRoundingCertificate
import Green35SidonSource

/-! A finite lower bound at the exact pointwise constant, with an explicit logarithmic condition. -/
namespace Green35SidonRounding
open Filter Finset Green35Sidon Green35Polynomial
open scoped Topology ENNReal

private theorem green_le_one : (Green35.c ⊤).toReal ≤ 1 := by
  have bound := indicator_green_upper (A:={0}) (n:=1) (g:=1) (by simp)
    (fun z => (card_filter_le _ _).trans (by simp : (({0}:Finset ℕ) ×ˢ {0}).card≤1))
  norm_num at bound
  change 1≤(Green35.c ⊤).toReal⁻¹ at bound
  simpa only [one_mul] using (le_div_iff₀ green_positive).mp (by simpa only [one_div] using bound :
    1≤1/(Green35.c ⊤).toReal)

private theorem failure_lt {N G : ℕ} {δ T : ℝ} (mass : (G:ℝ)/4 ≤ T)
    (threshold : 4*Real.log (2*(N:ℝ)+2) ≤ δ^2*G) : failure N G δ T<1 := by
  let z := 2*(N:ℝ)+2
  have zp : 0<z := by dsimp [z];positivity
  have ex : Real.exp (-(δ^2)*G/4) ≤ z⁻¹ := by
    rw [←Real.exp_log zp,←Real.exp_neg,Real.exp_le_exp]
    change -(δ^2)*(G:ℝ)/4 ≤ -Real.log (2*(N:ℝ)+2)
    linarith only [threshold]
  have first : Real.exp (-(δ^2)*T) ≤ z⁻¹ := by
    apply le_trans _ ex
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left mass (sq_nonneg δ)]
  calc failure N G δ T ≤ z⁻¹+(2*(N:ℝ))*z⁻¹ :=
         add_le_add first (mul_le_mul_of_nonneg_left ex (by positivity))
       _ = (1+2*(N:ℝ))/z := by rw [div_eq_mul_inv,add_mul,one_mul]
       _ < 1 := by rw [div_lt_one zp];dsimp [z];linarith

private theorem sampling_mass_lower {n h G : ℕ} (hh : 0<h) (ng : G≤n)
    {M δ : ℝ} (mp : 0<M) (m2 : M≤2) (dh : δ≤1/2) :
    (G:ℝ)/4 ≤ (1-δ)*Real.sqrt ((G:ℝ)*(n*h)/(((h:ℝ)+1)*M)) := by
  have hr : (1:ℝ)≤h := by exact_mod_cast hh
  have nr : (G:ℝ)≤n := by exact_mod_cast ng
  have cap : ((h:ℝ)+1)*M≤4*h := by
    have := mul_le_mul_of_nonneg_left m2 (show 0≤(h:ℝ)+1 by positivity)
    linarith
  have root : (G:ℝ)/2 ≤ Real.sqrt ((G:ℝ)*(n*h)/(((h:ℝ)+1)*M)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg ((G:ℝ)/2)),
      mul_le_mul_of_nonneg_right nr (show 0≤(G:ℝ)*h by positivity)]
  calc (G:ℝ)/4 = (1/2)*(G/2) := by ring
       _ ≤ _ := mul_le_mul (by linarith) root (by positivity) (by linarith)

/-- A fully numerical criterion for a finite lower bound. Taking `h=2G` gives
`n=N-2G+1`; the constant `sigma` is the pointwise supremum from the source. -/
theorem finite_rate {n h N G : ℕ} (hn : 0<n) (hh : 0<h) (eq : N=n+h-1)
    (ng : G≤n) (wide : 2*G≤h+1) {δ : ℝ} (hd : 0<δ) (dh : δ≤1/2)
    (threshold : 4*Real.log (2*(N:ℝ)+2) ≤ δ^2*G) :
    (1-2*δ)*(1-δ)*Real.sqrt ((G:ℝ)*(n*h)/((h:ℝ)+1))*sigma ≤ (extremal G N:ℝ) := by
  let c := (Green35.c ⊤).toReal
  let θ (j : ℕ) := 1/((j:ℝ)+1)
  let M (j : ℕ) := c+θ j
  let H := (G:ℝ)*(n*h)/((h:ℝ)+1)
  have cp : 0<c := green_positive
  have th : Tendsto θ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have conv : Tendsto M atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x:=c)).add th
  have last : Tendsto (fun j => Real.sqrt (1/M j)) atTop (𝓝 sigma) := by
    rw [sigma_eq];simpa only [one_div,B,c] using (conv.inv₀ cp.ne').sqrt
  apply le_of_tendsto' (last.const_mul ((1-2*δ)*(1-δ)*Real.sqrt H))
  intro j
  have jp : 0<θ j := by dsimp [θ];positivity
  have large : c < M j := lt_add_of_pos_right _ jp
  have mp := cp.trans large
  have m2 : M j≤2 := by
    have sj : θ j≤1 := (div_le_one (by positivity : (0:ℝ)<j+1)).mpr (by have := Nat.cast_nonneg (α:=ℝ) j;linarith)
    dsimp [M]
    linarith only [green_le_one,sj]
  let X := Real.sqrt ((G:ℝ)*(n*h)/(((h:ℝ)+1)*M j))
  have budget := failure_lt (δ:=δ) (sampling_mass_lower hh ng mp m2 dh) threshold
  obtain ⟨S,sub,low,cap⟩ := finite_green_rounding hn hh eq wide large hd dh budget
  have split : X=Real.sqrt H*Real.sqrt (1/M j) := by
    rw [←Real.sqrt_mul (by dsimp [H];positivity)]
    dsimp only [X,H]
    congr 1
    rw [div_mul_eq_div_div,div_eq_mul_one_div _ (M j)]
  change (1-2*δ)*((1-δ)*X)<S.card at low
  rw [split] at low
  exact le_trans (by linarith only [low.le] :
      (1-2*δ)*(1-δ)*Real.sqrt H*Real.sqrt (1/M j) ≤ S.card)
    (by exact_mod_cast le_extremal sub cap)

/-- Confidence parameter for `2N` possible sum fibres and the cardinality event. -/
noncomputable def slack (G N : ℕ) : ℝ := Real.sqrt (4*Real.log (2*(N:ℝ)+2)/(G:ℝ))

/-- Finite relative lower factor after choosing width `2G`. -/
noncomputable def factor (G N : ℕ) : ℝ :=
  (1-2*slack G N)*(1-slack G N)*
    Real.sqrt ((((N+1-2*G:ℕ):ℝ)/N)*((2*(G:ℝ))/(2*G+1)))

/-- Two directly checkable conditions suffice for the explicit relative lower estimate. -/
theorem interval_rate {G N : ℕ} (gp : 0<G) (room : 3*G≤N+1)
    (large : 16*Real.log (2*(N:ℝ)+2) ≤ G) :
    factor G N*sigma ≤ (extremal G N:ℝ)/Real.sqrt ((G:ℝ)*N) := by
  let n := N+1-2*G
  let h := 2*G
  have np : 0<N := by omega
  have den : (0:ℝ)<G := by exact_mod_cast gp
  have npos : (0:ℝ)<N := by exact_mod_cast np
  have lp : 0<Real.log (2*(N:ℝ)+2) := Real.log_pos (by linarith)
  have sp : 0<slack G N := Real.sqrt_pos.mpr (by positivity)
  have sq : (slack G N)^2=4*Real.log (2*(N:ℝ)+2)/G := Real.sq_sqrt (by positivity)
  have small : slack G N≤1/2 := by
    have le : (slack G N)^2≤1/4 := by
      rw [sq,div_le_iff₀ den];linarith only [large]
    nlinarith only [le,sq_nonneg (slack G N-1/2)]
  have rate := finite_rate (n:=n) (h:=h) (N:=N) (G:=G) (δ:=slack G N)
    (by dsimp [n];omega) (by dsimp [h];omega) (by dsimp [n,h];omega)
    (by dsimp [n];omega) (by dsimp [h];omega) sp small (by rw [sq,div_mul_cancel₀ _ den.ne'])
  rw [le_div_iff₀ (by positivity)]
  have root : Real.sqrt (((n:ℝ)/N)*((2*(G:ℝ))/(2*G+1))) * Real.sqrt ((G:ℝ)*N) =
      Real.sqrt ((G:ℝ)*(n*h)/((h:ℝ)+1)) := by
    rw [←Real.sqrt_mul (by positivity)]
    congr 1
    dsimp only [h]
    push_cast
    field_simp
  change (1-2*slack G N)*(1-slack G N)*Real.sqrt (((n:ℝ)/N)*((2*(G:ℝ))/(2*G+1)))*
    sigma*Real.sqrt ((G:ℝ)*N) ≤ _
  calc _ = (1-2*slack G N)*(1-slack G N)*
           (Real.sqrt (((n:ℝ)/N)*((2*(G:ℝ))/(2*G+1))) * Real.sqrt ((G:ℝ)*N))*sigma := by ring
       _ ≤ _ := by rw [root];exact rate

#print axioms slack
#print axioms factor
#print axioms interval_rate
#print axioms finite_rate
end Green35SidonRounding
