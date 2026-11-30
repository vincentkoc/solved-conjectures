import Green51NestedRemovalWitness
import Green51MacroscopicDeletionScale

/-! # A hypothetical macroscopic deletion law forces a tangency identity -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51UniformSliceSpectrum Green51SlicePoissonHistogram Green51RootedSumsetInfluence
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

theorem secant_identity (d s H : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    {lam ρ θ : ℝ} (positive : 0<lam) (rp : 0<ρ) (rs : ρ<1) (rθ : ρ<θ)
    (mass : Tendsto (fun i => (s i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 lam))
    (often : ∃ᶠ i in atTop, θ≤(H i:ℝ)/s i)
    (law : ∀ ε : ℝ, 0<ε → Tendsto (fun i => ((deletion_failures (d i) (s i) (H i) lam ε).card:ℝ)/
      ((2^(d i)).choose (s i):ℝ)) atTop (𝓝 0)) :
    exp (-(lam*(1-ρ)^2))=exp (-lam)*(1+2*lam*ρ) := by
  let t (i : ℕ) := retained ρ (s i)
  let mu := lam*(1-ρ)^2
  let Q (i : ℕ) : ℝ := ((s i-t i:ℕ):ℝ)*s i/(2:ℝ)^(d i)
  have q : Tendsto Q atTop (𝓝 (2*lam*ρ)) := discarded_scale d s gs rp.le rs.le mass
  have rate := removed_ratio s gs rp.le rs.le
  obtain ⟨K,par⟩ := critical_room d s gd positive mass
  have room : ∀ᶠ i in atTop,s i≤2^(d i) := par.mono fun _ h => h.2.2.1
  have small (i : ℕ) : t i≤ s i := retained_le rp.le _
  have tr : ∀ᶠ i in atTop,t i≤2^(d i) := room.mono fun i h => (small i).trans h
  have bound (ε : ℝ) (ep : 0<ε) : |exp (-mu)-exp (-lam)-(2*lam*ρ)*exp (-lam)|≤ε+ε+ε*(2*lam*ρ) := by
    have first := sumset_density d s gd gs room positive.le mass ep
    have second := sumset_density d t gd (retained_growth s gs rs) tr (show 0≤ mu by dsimp [mu];positivity) (retained_mass d s gs rs.le mass) ep
    have add := ((law ε ep).add first).add second
    have one := add.eventually_lt_const (by norm_num : (0:ℝ)+0+0<1)
    have ready := ((room.and (rate.eventually_lt_const rθ)).and ((tendsto_atTop.mp gs) 1)).and one
    have qr := (tendsto_const_nhds (x:=exp (-mu)-exp (-lam))).sub (q.mul_const (exp (-lam)))
    apply le_of_tendsto_of_tendsto_of_frequently qr.abs ((tendsto_const_nhds (x:=ε+ε)).add (q.const_mul ε))
    apply (often.and_eventually ready).mono
    intro i pair
    obtain ⟨hi,⟨⟨rn,rh⟩,sp⟩,sum⟩ := pair
    have sp' : (0:ℝ)< s i := by exact_mod_cast (show 0< s i by omega)
    have hw : s i-t i ≤ H i := by
      have b := (div_le_div_iff_of_pos_right sp').mp (le_trans rh.le hi)
      exact_mod_cast b
    exact normalized_test (small i) rn hw sum
  have zero : |exp (-mu)-exp (-lam)-(2*lam*ρ)*exp (-lam)|=0 := by
    by_contra! nonzero
    let x := |exp (-mu)-exp (-lam)-(2*lam*ρ)*exp (-lam)|
    have p : 0<x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm nonzero)
    have den : 0<2+2*lam*ρ := by positivity
    have b := bound (x/(2*(2+2*lam*ρ))) (by positivity)
    change x≤_ at b
    field_simp at b
    nlinarith only [b,mul_pos positive rp]
  have id := abs_eq_zero.mp zero
  change exp (-mu)=_
  linarith

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.secant_identity
