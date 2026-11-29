import Green33SidonCoreFinite

/-! The maximum proportion of a critical cyclic almost-cover in a Sidon set. -/
namespace Green33SidonCore
open Finset Filter
open scoped Pointwise Topology

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The relaxed inequality also covers the empty Sidon subset. -/
theorem weak_holes (A I : Finset G) (si : IsSidon (I : Set G)) (inside : I⊆A) :
    3*Fintype.card G≤A.card^2+3*A.card+2*(A\I).card^2+4*(univ\(A+A)).card := by
  rcases I.eq_empty_or_nonempty with rfl|ne
  · rw [sdiff_empty,card_sdiff_of_subset (subset_univ _),card_univ]
    have upper := Green33SidonLayerRepairs.sum_upper A
    have cap := card_le_univ (A+A)
    omega
  · have := finite_holes A I si ne inside
    omega

/-- A finite bound on every Sidon subset, with ordinary diagonal sums allowed. -/
theorem normalized (A I : Finset G) (si : IsSidon (I : Set G)) (inside : I⊆A) :
    let q : ℝ := Fintype.card G
    let x := (A.card:ℝ)/Real.sqrt q
    (I.card:ℝ)/Real.sqrt q ≤
      x-Real.sqrt ((3-x^2-3*x/Real.sqrt q-4*((univ\(A+A)).card:ℝ)/q)/2) := by
  dsimp only
  let q := (Fintype.card G:ℝ)
  have qp : 0<q := by dsimp [q];exact_mod_cast Fintype.card_pos
  let t := Real.sqrt q
  have tp : 0<t := Real.sqrt_pos.mpr qp
  have tt : t^2=q := Real.sq_sqrt qp.le
  let s := ((A\I).card:ℝ)
  let k := (A.card:ℝ)
  let h := ((univ\(A+A)).card:ℝ)
  have side : 3*q≤k^2+3*k+2*s^2+4*h := by
    dsimp only [q,k,s,h]
    exact_mod_cast weak_holes A I si inside
  have neg : Real.sqrt ((3-(k/t)^2-3*(k/t)/t-4*h/q)/2) ≤ s/t := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by dsimp [s];positivity,?_⟩
    rw [←tt]
    field_simp [ne_of_gt tp]
    nlinarith only [side,tt]
  have sz : s+(I.card:ℝ)=k := by
    dsimp only [s,k]
    exact_mod_cast card_sdiff_add_card_eq_card inside
  change (I.card:ℝ)/t≤k/t-_
  have split : s/t+(I.card:ℝ)/t=k/t := by rw [←add_div,sz]
  linarith only [neg,split]

/-- Uniformly over all Sidon subsets of an ordinary cyclic almost-cover at
Green's size, at most half the labels can belong to one Sidon set in the limit. -/
theorem critical_half {N : ℕ→ℕ+} (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (A : ∀ i,Finset (ZMod (N i)))
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt ((N i:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (cover : Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/((N i:ℕ):ℝ)) atTop (𝓝 0))
    {ε : ℝ} (ep : 0<ε) : ∀ᶠ i in atTop,∀ I⊆A i, IsSidon (I : Set (ZMod (N i))) →
      (I.card:ℝ)≤(1/2+ε)*(A i).card := by
  let t (i : ℕ) := Real.sqrt ((N i:ℕ):ℝ)
  let x (i : ℕ) := ((A i).card:ℝ)/t i
  let h (i : ℕ) := ((univ\(A i+A i)).card:ℝ)/((N i:ℕ):ℝ)
  let a := Real.sqrt 2
  change Tendsto x atTop (𝓝 a) at size
  change Tendsto h atTop (𝓝 0) at cover
  have tt : Tendsto t atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have ap : 0<a := by dsimp [a];positivity
  have aa : a^2=2 := Real.sq_sqrt (by norm_num)
  have inside := ((((tendsto_const_nhds (x:=(3:ℝ))).sub (size.pow 2)).sub
    ((size.const_mul 3).div_atTop tt)).sub (cover.const_mul 4)).div_const 2
  have root : Real.sqrt ((3-a^2-0-4*0)/2)=a/2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by rw [aa];norm_num) (by positivity)).mpr
    nlinarith only [aa]
  have lim := size.sub inside.sqrt
  rw [root] at lim
  have small : a-a/2<(1/2+ε)*a := by nlinarith only [mul_pos ep ap]
  filter_upwards [lim.eventually_lt (size.const_mul (1/2+ε)) small] with i hi I sub sid
  have b := normalized (A i) I sid sub
  dsimp only at b
  rw [ZMod.card] at b
  have tp : 0<t i := Real.sqrt_pos.mpr (by exact_mod_cast (N i).pos)
  have b' : (I.card:ℝ)/t i≤x i-Real.sqrt ((3-(x i)^2-3*x i/t i-4*h i)/2) := by
    simpa only [x,t,h,mul_div_assoc] using b
  have tmp : (I.card:ℝ)/t i<(1/2+ε)*x i := b'.trans_lt hi
  change _<(1/2+ε)*(((A i).card:ℝ)/t i) at tmp
  rw [←mul_div_assoc] at tmp
  exact (div_lt_div_iff_of_pos_right tp).mp tmp |>.le

#print axioms normalized
#print axioms weak_holes
#print axioms critical_half
end Green33SidonCore
