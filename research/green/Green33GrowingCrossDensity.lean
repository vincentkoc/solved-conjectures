import Green33CrossSlideMean

/-! Diagonal layer sums are negligible for growing quotient orders at the critical size. -/
open Finset Filter Green33LayerSlides
open scoped Pointwise Topology
namespace Green33SlideFloor
variable {H:Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m:ℕ+}

/-- Number of ordered pairs of elements coming from one quotient layer. -/
noncomputable def squareLoad (π:H→+ZMod m) (T:Finset H):ℝ := ∑ c:ZMod m,((layer π T c).card:ℝ)^2

theorem cross_loss (π:H→+ZMod m) (T:Finset H) (full:T+T=univ) :
    (Fintype.card H:ℝ)≤(crossSet π T).card+squareLoad π T := by
  classical
  let X:=crossSet π T
  let L:=layer π T
  have sub:(univ:Finset H)⊆X∪univ.biUnion (fun c=>L c+L c):=by
    intro y _
    have hy:y∈T+T:=by rw [full];exact mem_univ _
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hy
    rw [mem_union]
    by_cases same:π a=π b
    · right
      exact mem_biUnion.mpr ⟨π a,mem_univ _,add_mem_add (mem_filter.mpr ⟨ha,rfl⟩) (mem_filter.mpr ⟨hb,same.symm⟩)⟩
    · left
      exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,same⟩,rfl⟩
  have n:(Fintype.card H)≤X.card+∑ c:ZMod m,(L c).card*(L c).card:=by
    rw [←card_univ]
    apply ((card_le_card sub).trans (card_union_le ..)).trans
    exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun _ _=>card_add_le)) _
  unfold squareLoad
  simp only [pow_two]
  exact_mod_cast n

omit [Fintype H] [DecidableEq H] in
private theorem load_cap (π:H→+ZMod m) (T:Finset H) (B:ℝ)
    (cap:∀ c:ZMod m,((layer π T c).card:ℝ)≤B) :
    squareLoad π T≤T.card*B := by
  let L:=layer π T
  have total:∑ c:ZMod m,(L c).card=T.card:=by simpa [L,layer] using sum_card_fiberwise_eq_card_filter T (univ:Finset (ZMod m)) π
  have sum:(∑ c:ZMod m,((L c).card:ℝ))=T.card:=by exact_mod_cast total
  unfold squareLoad
  simp only [pow_two]
  rw [←sum, sum_mul]
  exact sum_le_sum fun c _=>mul_le_mul_of_nonneg_left (cap c) (by positivity)
#print axioms cross_loss

variable {ι:Type*} {l:Filter ι}
theorem layer_square_small (n m:ι→ℕ+) (T:∀ i,Finset (ZMod (n i)))
    (π:∀ i,ZMod (n i)→+ZMod (m i)) (onto:∀ i,Function.Surjective (π i))
    (grow:Tendsto (fun i=>(n i).val) l atTop) (quot:Tendsto (fun i=>(m i).val) l atTop)
    (full:∀ i,T i+T i=univ)
    (crit:Tendsto (fun i=>((T i).card:ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i=>squareLoad (π i) (T i)/(n i:ℝ)) l (𝓝 0) := by
  let N (i:ι):ℝ:=n i
  let M (i:ι):ℝ:=m i
  let k (i:ι):ℝ:=(T i).card
  let K (i:ι):ℝ:=Real.sqrt (k i^2+2*k i-2*N i)
  have np (i:ι):0<N i:=by dsimp [N];exact_mod_cast (n i).pos
  have mp (i:ι):0<M i:=by dsimp [M];exact_mod_cast (m i).pos
  have bound (i:ι) (c:ZMod (m i)):
      ((layer (π i) (T i) c).card:ℝ)≤k i/M i+K i := by
    have est:=fiber_character_bound (π i) (T i) c (K i) (Real.sqrt_nonneg _) (by
      intro χ nz
      have pull:χ.compAddMonoidHom (π i)≠0:=by
        intro eq;apply nz
        refine AddChar.ext _ _ (fun x=>?_);obtain ⟨a,rfl⟩:=(onto i) x
        exact congrArg (fun f:AddChar (ZMod (n i)) ℂ=>f a) eq
      have h:=Green33Fourier.character_norm_sq_bound (T i) (full i) _ pull
      rw [ZMod.card] at h
      apply Real.le_sqrt_of_sq_le
      change ‖∑ a∈T i,χ ((π i) a)‖^2+2*N i≤k i^2+2*k i at h
      linarith)
    rw [ZMod.card] at est
    have le: M i*((layer (π i) (T i) c).card:ℝ)-k i≤M i*K i := (le_abs_self _).trans est
    apply (sub_le_iff_le_add).mp
    apply (le_div_iff₀ (mp i)).mpr
    linarith
  obtain ⟨lin,quad⟩:=Green33TailEnergy.card_limits n (fun i=>(T i).card) grow crit
  have raw:Tendsto (fun i=>(k i^2+2*k i-2*N i)/N i) l (𝓝 0):=by
    have eq (i:ι):(k i^2+2*k i-2*N i)/N i=k i^2/N i+2*(k i/N i)-2:=by field_simp [(np i).ne']
    simp_rw [eq]
    simpa using (quad.add (lin.const_mul 2)).sub_const 2
  have small:Tendsto (fun i=>K i/Real.sqrt (N i)) l (𝓝 0):=by
    simpa only [Real.sqrt_div' _ (np _).le,Real.sqrt_zero,K] using raw.sqrt
  have inv:Tendsto (fun i=>(1:ℝ)/M i) l (𝓝 0):=(tendsto_const_div_atTop_nhds_zero_nat 1).comp quot
  have err:Tendsto (fun i=>k i*(k i/M i+K i)/N i) l (𝓝 0):=by
    have e:=((quad.mul inv).add (crit.mul small))
    simp only [mul_zero,add_zero] at e
    apply e.congr
    intro i
    change k i^2/N i*(1/M i)+(k i/Real.sqrt (N i))*(K i/Real.sqrt (N i))=_
    rw [div_mul_div_comm (k i) (Real.sqrt (N i)),←sq,Real.sq_sqrt (np i).le]
    field_simp
  have nonneg (i:ι):0 ≤ squareLoad (π i) (T i)/N i:=
    div_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) (np i).le
  apply squeeze_zero nonneg _ err
  intro i
  exact div_le_div_of_nonneg_right (load_cap _ _ _ (bound i)) (np i).le
#print axioms layer_square_small

theorem cross_density_one (n m:ι→ℕ+) (T:∀ i,Finset (ZMod (n i)))
    (π:∀ i,ZMod (n i)→+ZMod (m i)) (onto:∀ i,Function.Surjective (π i))
    (grow:Tendsto (fun i=>(n i).val) l atTop) (quot:Tendsto (fun i=>(m i).val) l atTop)
    (full:∀ i,T i+T i=univ)
    (crit:Tendsto (fun i=>((T i).card:ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i=>((crossSet (π i) (T i)).card:ℝ)/(n i:ℝ)) l (𝓝 1) := by
  have err:=layer_square_small n m T π onto grow quot full crit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (h:=fun _=>1) (by simpa using err.const_sub 1) tendsto_const_nhds
  · intro i
    have b:=cross_loss (π i) (T i) (full i)
    rw [ZMod.card] at b
    have pos:0<(n i:ℝ):=by exact_mod_cast (n i).pos
    change 1-squareLoad (π i) (T i)/(n i:ℝ) ≤ _/(n i:ℝ)
    rw [sub_div' pos.ne',div_le_div_iff_of_pos_right pos]
    linarith
  · intro i
    apply (div_le_iff₀ (by exact_mod_cast (n i).pos : (0:ℝ)<n i)).mpr
    simpa [ZMod.card] using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ (crossSet (π i) (T i)))

theorem growing_mean_floor (n m:ι→ℕ+) (T:∀ i,Finset (ZMod (n i)))
    (π:∀ i,ZMod (n i)→+ZMod (m i)) (onto:∀ i,Function.Surjective (π i))
    (grow:Tendsto (fun i=>(n i).val) l atTop) (quot:Tendsto (fun i=>(m i).val) l atTop)
    (full:∀ i,T i+T i=univ)
    (crit:Tendsto (fun i=>((T i).card:ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2))) :
    ∀ ε:ℝ,0<ε → ∀ᶠ i in l,1-Real.exp (-1)-ε < meanCoverage (π i) (T i) := by
  intro ε pos
  have lim:=(cross_density_one n m T π onto grow quot full crit).const_mul (1-Real.exp (-1))
  simp only [mul_one] at lim
  filter_upwards [lim.eventually_const_lt (show 1-Real.exp (-1)-ε<1-Real.exp (-1) by linarith)] with i h
  apply h.trans_le
  simpa only [ZMod.card,mul_div_assoc] using cross_mean_floor (π i) (onto i) (T i)
#print axioms cross_density_one
#print axioms growing_mean_floor
end Green33SlideFloor
