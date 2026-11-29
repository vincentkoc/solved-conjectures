import Green33RuzsaLimitingTradeoff

/-! An unrestricted family at Green's proposed density must place a positive
fraction of p labels outside every reflected Ruzsa carrier at these orders. -/
namespace Green33RuzsaRows
open Finset Filter
open scoped Pointwise Topology

/-- The smaller root of the limiting quadratic at a = sqrt 2. -/
noncomputable def outsiderConstant : ℝ :=
  Real.sqrt 2-(1+Real.sqrt 97)/8

theorem outsiderConstant_gt : (1:ℝ)/18<outsiderConstant := by
  have low : (140:ℝ)/99<Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have high : Real.sqrt 97<(197:ℝ)/20 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold outsiderConstant
  linarith

/-- The outside lower limit is at least 0.0581063… after division by p.
The original ambient normalization is sqrt(p(p−1)). -/
theorem critical_outsiders {p : ℕ→ℕ} [∀ i,Fact (p i).Prime] (grow : Tendsto p atTop atTop)
    (e : ∀ i,ZMod (order (p i)) ≃+ Space (ZMod (p i)))
    (b t : ∀ i,ZMod (order (p i))) (A : ∀ i,Finset (ZMod (order (p i))))
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt ((order (p i):ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (cover : Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/((order (p i):ℕ):ℝ)) atTop (𝓝 0)) :
    outsiderConstant≤liminf (fun i => ((A i\carrierAt (e i) (b i) (t i)).card:ℝ)/(p i:ℝ)) atTop ∧
    ∀ᶠ i in atTop,p i<18*(A i\carrierAt (e i) (b i) (t i)).card := by
  let U (i : ℕ) := ((A i\carrierAt (e i) (b i) (t i)).card:ℝ)/(p i:ℝ)
  let z := liminf U atTop
  let s := Real.sqrt 2
  let B := 8*s-1
  have trade : 2+z+4*z^2 ≤ s+8*z*s := cyclic_tradeoff grow e b t A size cover
  have square : s^2=2 := Real.sq_sqrt (by norm_num)
  have sq : (B-8*z)^2≤97 := by dsimp [B];nlinarith only [trade,square]
  have bound : outsiderConstant≤z := by
    have h : B-8*z≤Real.sqrt 97 := by
      by_cases nonneg : 0≤B-8*z
      · exact (Real.le_sqrt nonneg ((sq_nonneg _).trans sq)).mpr sq
      · exact (le_of_not_ge nonneg).trans (Real.sqrt_nonneg _)
    change s-(1+Real.sqrt 97)/8≤z
    dsimp [B] at h
    linarith
  refine ⟨bound,?_⟩
  have lower : atTop.IsBoundedUnder (·≥·) U := isBoundedUnder_of ⟨0,fun _ => by dsimp [U];positivity⟩
  filter_upwards [eventually_lt_of_lt_liminf (outsiderConstant_gt.trans_le bound) lower] with i hi
  have pp := (Fact.out : (p i).Prime).pos
  change 1/18<((A i\carrierAt (e i) (b i) (t i)).card:ℝ)/(p i:ℝ) at hi
  have r := (lt_div_iff₀ (by positivity)).mp hi
  exact_mod_cast (show (p i:ℝ)<18*((A i\carrierAt (e i) (b i) (t i)).card:ℝ) by linarith only [r])

/-- Explicit finite form. A family whose cap on missing residues is fixed at
one part in 2048 of p² still needs more than p/18 outside labels at this size. -/
theorem finite_one_eighteenth {p : ℕ} [Fact p.Prime] (large : 4294967296≤p)
    (e : ZMod (order p) ≃+ Space (ZMod p)) (b t : ZMod (order p)) (A : Finset (ZMod (order p)))
    (size : 70*A.card≤99*p) (cover : 2048*(univ\(A+A)).card≤p^2) :
    p<18*(A\carrierAt e b t).card := by
  by_contra! small
  let u := (A\carrierAt e b t).card
  have fin := transported_rigidity (by omega : 256≤p) e b t A
  change (2*p+u)*p+4*u^2≤_ at fin
  change 18*u≤p at small
  have root : 65536≤p.sqrt := Nat.le_sqrt'.mpr large
  have fit : 65536*p.sqrt≤p := (Nat.mul_le_mul_right _ root).trans (by simpa [pow_two] using Nat.sqrt_le' p)
  have scale := Nat.mul_le_mul_right p large
  have pp := (Fact.out : p.Prime).pos
  nlinarith only [fin,cover,Nat.mul_le_mul_right p fit,Nat.mul_le_mul_left u size,
    Nat.mul_le_mul_right p size,Nat.mul_le_mul_right p small,small,scale,pp,Nat.zero_le (u^2)]

/-- The exact sumset and absolute size tolerance from pinned Green 33, restricted
to orders p(p−1). The positive tolerance is 99/70−sqrt 2. -/
theorem pinned_exact_cover {p : ℕ} [Fact p.Prime] (large : 4294967296≤p)
    (e : ZMod (order p) ≃+ Space (ZMod p)) (b t : ZMod (order p)) (A : Finset (ZMod (order p)))
    (full : A+A=univ)
    (size : |(A.card:ℝ)/Real.sqrt ((order p:ℕ):ℝ)-Real.sqrt 2|<99/70-Real.sqrt 2) :
    p<18*(A\carrierAt e b t).card := by
  apply finite_one_eighteenth large e b t A _ (by simp [full])
  have tol := (abs_lt.mp size).2
  have ratio : (A.card:ℝ)/Real.sqrt ((order p:ℕ):ℝ)<99/70 := by linarith
  have root : Real.sqrt ((order p:ℕ):ℝ)≤p := (Real.sqrt_le_iff).mpr ⟨by positivity,by
    exact_mod_cast (show (order p:ℕ)≤p^2 by
      change (p-1)*p≤p^2
      simpa only [pow_two] using Nat.mul_le_mul_right p (Nat.sub_le p 1))⟩
  have len := (lt_div_iff₀ (by positivity : (0:ℝ)<70)).mp
    (show (A.card:ℝ)<99*(p:ℝ)/70 by
      have g := (div_lt_iff₀ (by positivity)).mp ratio
      linarith only [g,root])
  exact_mod_cast (show (70:ℝ)*A.card≤99*(p:ℝ) by linarith only [len])

#print axioms pinned_exact_cover
#print axioms finite_one_eighteenth
#print axioms outsiderConstant
#print axioms outsiderConstant_gt
#print axioms critical_outsiders
end Green33RuzsaRows
