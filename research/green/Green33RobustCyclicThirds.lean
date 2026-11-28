import Green33RobustThirds
/-! Finite obstructions and an explicit size certificate in the cyclic kernel. -/
open Green33LayerSlides Finset
open scoped Pointwise
namespace Green33RobustThirds

def thirdsProjection (q:ℕ+) : ZMod (3*q.val)→+ZMod 3 :=
  (ZMod.castHom (dvd_mul_right 3 q.val) (ZMod 3)).toAddMonoidHom

theorem projection_onto (q:ℕ+) : Function.Surjective (thirdsProjection q) :=
  ZMod.castHom_surjective (dvd_mul_right _ _)

theorem kernel_order (q:ℕ+) : Fintype.card (thirdsProjection q).ker=q.val := by
  let π:=thirdsProjection q
  let s:=Function.surjInv (projection_onto q)
  have eq:=Fintype.card_congr (sectionCoordinates π s (Function.rightInverse_surjInv _))
  simp only [Fintype.card_prod,ZMod.card] at eq
  change 3*Fintype.card (thirdsProjection q).ker=3*q.val at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3) eq

noncomputable def kernelEquiv (q:ℕ+) : ZMod q ≃+ (thirdsProjection q).ker := by
  have cardinal:Nat.card (thirdsProjection q).ker=q.val:=(Nat.card_eq_fintype_card).trans (kernel_order q)
  exact (ZMod.ringEquivCongr cardinal.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv inferInstance)

theorem transport_basis {G K:Type*} [AddCommGroup G] [AddCommGroup K] [DecidableEq G]
    [DecidableEq K] [Fintype G] [Fintype K] (e:G≃+K) (B:Finset G) (full:B+B=univ) :
    B.image e+B.image e=univ ∧ (B.image e).card=B.card := by
  constructor
  · apply eq_univ_of_forall
    intro y
    have h:e.symm y∈B+B:=by rw [full];exact mem_univ _
    obtain ⟨a,ha,b,hb,ab⟩:=mem_add.mp h
    refine mem_add.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,?_⟩
    rw [←map_add,ab,AddEquiv.apply_symm_apply]
  · exact card_image_of_injective _ e.injective
#print axioms kernelEquiv
#print axioms transport_basis

open Green33RobustLayers Green33ReflectionRigidity

/-- The index-three obstruction in the cyclic group of order 3q. -/
theorem cyclic_bound (q:ℕ+) (T:Finset (ZMod (3*q.val))) (robust:Robust (m:=3) (thirdsProjection q) T) :
    8*q.val≤T.card^2+8 := by
  let onto:=projection_onto q
  have h:=(robust_estimates _ onto (Function.surjInv onto) (Function.rightInverse_surjInv _) T robust).1
  rwa [kernel_order] at h

theorem lift_basis (q:ℕ+) (B:Finset (ZMod q)) (full:B+B=univ) :
    ∃ T:Finset (ZMod (3*q.val)), Robust (m:=3) (thirdsProjection q) T ∧ T.card=2*B.card := by
  let onto:=projection_onto q
  obtain ⟨full',card⟩:=transport_basis (kernelEquiv q) B full
  obtain ⟨T,good,size⟩:=two_copies _ onto (Function.surjInv onto) (Function.rightInverse_surjInv _) _ full'
  exact ⟨T,good,by rwa [card] at size⟩

theorem sharp_nine :
    ∃ T:Finset (ZMod (3*(3:ℕ+).val)), Robust (m:=3) (thirdsProjection 3) T ∧ 8*3=T.card^2+8 := by
  let B:Finset (ZMod (3:ℕ+)):={0,1}
  have full:B+B=univ:=by decide
  obtain ⟨T,robust,size⟩:=lift_basis 3 B full
  exact ⟨T,robust,by rw [size];decide⟩

private theorem normalized_lower {q b:ℝ} (qp:0<q) (bn:0≤b) (bound:2*q≤b^2+2) :
    Real.sqrt (2-2/q)≤b/Real.sqrt q := by
  apply (Real.sqrt_le_left (div_nonneg bn (Real.sqrt_nonneg _))).mpr
  rw [div_pow,Real.sq_sqrt qp.le,le_div_iff₀ qp,sub_mul,div_mul_cancel₀ _ qp.ne']
  linarith

private theorem normalized_upper {q b k:ℝ} (qp:0<q)
    (bound:2*b≤k+Real.sqrt (k^2-8*q)) :
    b/Real.sqrt q≤(k/Real.sqrt q+Real.sqrt ((k/Real.sqrt q)^2-8))/2 := by
  have eq:(k/Real.sqrt q)^2-8=(k^2-8*q)/q:=by
    rw [div_pow,Real.sq_sqrt qp.le]
    field_simp
  rw [eq,Real.sqrt_div' _ qp.le,←add_div,div_div]
  have sp:=Real.sqrt_pos.mpr qp
  apply (le_div_iff₀ (mul_pos sp (by norm_num))).mpr
  rw [←mul_assoc,div_mul_cancel₀ _ sp.ne',mul_comm]
  exact bound

/-- At critical robust size this certificate returns a full basis of the
literal cyclic kernel and squeezes its normalized size on both sides. -/
theorem extract_basis (q:ℕ+) (T:Finset (ZMod (3*q.val))) (robust:Robust (m:=3) (thirdsProjection q) T)
    (small:(T.card:ℝ)^2<9*q.val) :
    ∃ B:Finset (ZMod q), B+B=univ ∧ Real.sqrt (2-2/(q:ℝ))≤(B.card:ℝ)/Real.sqrt q ∧
      (B.card:ℝ)/Real.sqrt q≤((T.card:ℝ)/Real.sqrt q+Real.sqrt (((T.card:ℝ)/Real.sqrt q)^2-8))/2 := by
  let onto:=projection_onto q
  have est:=(robust_estimates _ onto (Function.surjInv onto) (Function.rightInverse_surjInv _) T robust).2
  rw [kernel_order] at est
  obtain ⟨c,full,upper⟩:=est small
  obtain ⟨full',size⟩:=transport_basis (kernelEquiv q).symm _ full
  refine ⟨_,full',?_,?_⟩
  · apply normalized_lower (by exact_mod_cast q.pos) (by positivity)
    have floor:=order_bound _ full'
    rw [ZMod.card] at floor
    exact_mod_cast floor
  · rw [size]
    exact normalized_upper (by exact_mod_cast q.pos) upper
#print axioms cyclic_bound
#print axioms lift_basis
#print axioms sharp_nine
#print axioms extract_basis

end Green33RobustThirds
