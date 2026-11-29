import Green33BasisComplementSurplus

/-! Second-order tradeoffs between the size of a full additive basis and
the overcoverage of a complementary family of translates. -/
namespace Green33MixedKernel
open Filter Finset
open scoped Classical Pointwise Topology

noncomputable def basisDefect (b n : ℝ) := (b^2-2*n)/b
noncomputable def coverDefect (b c n : ℝ) := (b*c-n)/b

theorem scaled_product (b c n : ℝ) (pos : 0 < b)
    (raw : (b-1)*(b-2) ≤ (b+b*c-n-c)*(b^2+b-2*n)) :
    (1-1/b)*(1-2/b) ≤ (1+coverDefect b c n-c/b)*(1+basisDefect b n) := by
  unfold basisDefect coverDefect
  convert! div_le_div_of_nonneg_right raw (sq_nonneg b) using 1
  all_goals field_simp [pos.ne']
  all_goals ring

theorem second_order {ι : Type*} (l : Filter ι) [l.NeBot] (b c n : ι → ℝ) (d e : ℝ)
    (growth : Tendsto b l atTop)
    (basis : Tendsto (fun i=>basisDefect (b i) (n i)) l (𝓝 d))
    (cover : Tendsto (fun i=>coverDefect (b i) (c i) (n i)) l (𝓝 e))
    (product : ∀ᶠ i in l, (b i-1)*(b i-2) ≤ (b i+b i*c i-n i-c i)*(b i^2+b i-2*n i)) :
    1 ≤ (1/2+e)*(1+d) := by
  have pos : ∀ᶠ i in l,0 < b i := growth.eventually_gt_atTop _
  have vanish := (cover.sub (basis.div_const 2)).div_atTop growth
  have ratio : Tendsto (fun i=>c i/b i) l (𝓝 (1/2)) := by
    have h := tendsto_const_nhds.add vanish (a:=1/2)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [pos] with i hi
    dsimp only [basisDefect,coverDefect,Pi.add_apply,Pi.sub_apply,Pi.div_apply]
    field_simp [hi.ne']
    ring
  have inv1 : Tendsto (fun i=>1/b i) l (𝓝 0) := tendsto_const_nhds.div_atTop growth
  have inv2 : Tendsto (fun i=>2/b i) l (𝓝 0) := tendsto_const_nhds.div_atTop growth
  have left := (tendsto_const_nhds.sub inv1 (a:=1)).mul (tendsto_const_nhds.sub inv2 (a:=1))
  have right := ((tendsto_const_nhds.add cover (a:=1)).sub ratio).mul (tendsto_const_nhds.add basis (a:=1))
  have bound := le_of_tendsto_of_tendsto left right (by
    filter_upwards [pos,product] with i hi h
    exact scaled_product _ _ _ hi h)
  simp only [sub_zero,one_mul] at bound
  linarith only [bound]

theorem basis_complement_tradeoff {ι : Type*} (l : Filter ι) [l.NeBot] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    (B C : (i : ι) → Finset (G i)) (BB : ∀ i,B i+B i=univ) (BC : ∀ i,B i+C i=univ)
    (d e : ℝ) (growth : Tendsto (fun i=>((B i).card:ℝ)) l atTop)
    (db : Tendsto (fun i=>basisDefect (B i).card (Fintype.card (G i))) l (𝓝 d))
    (ec : Tendsto (fun i=>coverDefect (B i).card (C i).card (Fintype.card (G i))) l (𝓝 e)) :
    1 ≤ (1/2+e)*(1+d) :=
  second_order l _ _ _ d e growth db ec (Eventually.of_forall (fun i=>complement_product_bound (B i) (C i) (BB i) (BC i)))

#print axioms scaled_product
#print axioms second_order
#print axioms basis_complement_tradeoff
end Green33MixedKernel
