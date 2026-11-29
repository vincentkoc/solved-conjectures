import Green33ApproximateCovers
import Green33LinearDefectFrequency
import Green33UniformDefectCount
import Mathlib.Analysis.Real.Sqrt

/-!
# Linear defect events and the pinned cyclic question
-/

/-! The natural size and coverage normalizations follow from the two linear budgets. -/
open Finset Filter Green33CoverCounting Green33TranslateOverlap
open scoped Pointwise Topology
namespace Green33AbsoluteCounting

private theorem divide_square {ι : Type*} {l : Filter ι} (k : ι→ℕ) (kg : Tendsto k l atTop)
    (C : ℝ) (f : ι→ℝ) (non : ∀ i,0≤f i) (cap : ∀ i,f i≤C*(k i:ℝ)) :
    Tendsto (fun i => f i/(k i:ℝ)^2) l (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=C)).div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp kg)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds h
  · exact Eventually.of_forall fun i => div_nonneg (non i) (sq_nonneg _)
  · filter_upwards [kg.eventually (eventually_gt_atTop 0)] with i pos
    have p : (0:ℝ)<k i := by exact_mod_cast pos
    calc
      _ ≤ C*(k i:ℝ)/(k i:ℝ)^2 := div_le_div_of_nonneg_right (cap i) (sq_nonneg _)
      _ = C/(k i:ℝ) := by field_simp

theorem linear_window_limits {ι : Type*} {l : Filter ι} (G : ι→Type*) [∀ i,AddCommGroup (G i)]
    [∀ i,Fintype (G i)] [∀ i,DecidableEq (G i)] (k : ι→ℕ) (C : ℕ)
    (A : (i : ι)→Finset (G i)) (kg : Tendsto k l atTop)
    (mem : ∀ i,A i∈linearDefectSeeds (G i) (k i) C) :
    Tendsto (fun i => (k i:ℝ)/Real.sqrt (Fintype.card (G i))) l (𝓝 (Real.sqrt 2)) ∧
    Tendsto (fun i => (((A i)+(A i))ᶜ.card:ℝ)/Fintype.card (G i)) l (𝓝 0) := by
  let n (i : ι) : ℝ := Fintype.card (G i)
  let h (i : ι) : ℝ := ((A i)+(A i))ᶜ.card
  let e (i : ι) : ℝ := sumExcess (A i)
  have part i := mem_filter.mp (mem i)
  have sz i := (mem_powersetCard.mp (part i).1).2
  have hs := divide_square k kg C h (fun i => Nat.cast_nonneg _) (fun i => by dsimp [h];exact_mod_cast (part i).2.1)
  have es := divide_square k kg C e (fun i => Nat.cast_nonneg _) (fun i => by dsimp [e];exact_mod_cast (part i).2.2)
  have small := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp kg)
  have half : Tendsto (fun i => n i/(k i:ℝ)^2) l (𝓝 (1/2)) := by
    have lim := (((tendsto_const_nhds (x:=(1:ℝ))).add small).div_const 2).add (hs.sub es)
    norm_num at lim
    apply lim.congr'
    filter_upwards [kg.eventually (eventually_gt_atTop 0)] with i pos
    have p : (0:ℝ)<k i := by exact_mod_cast pos
    have id := deviation_identity (A i)
    change ((A i).card:ℝ)^2+2*(A i).card-2*n i+4*h i=2*e i+(A i).card+2*h i at id
    rw [sz i] at id
    change (1+(k i:ℝ)⁻¹)/2+(h i/(k i:ℝ)^2-e i/(k i:ℝ)^2)=n i/(k i:ℝ)^2
    field_simp
    nlinarith
  constructor
  · have root := half.sqrt.inv₀ (by positivity)
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,one_div,inv_inv] at root
    apply root.congr
    intro i
    rw [Real.sqrt_div (show 0≤n i from Nat.cast_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),inv_div]
  · have quot := hs.div half (by norm_num)
    norm_num at quot
    apply quot.congr'
    filter_upwards [kg.eventually (eventually_gt_atTop 0)] with i hk
    have p : (0:ℝ)<k i := by exact_mod_cast hk
    change h i/(k i:ℝ)^2/(n i/(k i:ℝ)^2)=h i/n i
    field_simp

#print axioms linear_window_limits
end Green33AbsoluteCounting

/-! A cyclic sequence satisfying the two linear budgets would give Green 33
and have a sharp leading logarithmic probability. -/
open Finset Filter Green33StrictReduction Green33ApproximateCovers
open scoped Pointwise Topology
namespace Green33AbsoluteCounting

/-- Existence in a bounded linear window is a sufficient condition. The
hypothesis includes near-covers with missing residues at the original moduli. -/
theorem green_of_linear_events (N : ℕ→ℕ+) (k : ℕ→ℕ) (C : ℕ) (kg : Tendsto k atTop atTop)
    (non : ∀ i,(linearDefectSeeds (ZMod (N i)) (k i) C).Nonempty) :
    OrdinaryLimit ∧ Tendsto (fun i => Real.log
      ((linearDefectSeeds (ZMod (N i)) (k i) C).card/((N i).val.choose (k i):ℝ))/
      ((k i:ℝ)*Real.log (k i))) atTop (𝓝 (-1)) := by
  classical
  choose A mem using non
  have norm := linear_window_limits (fun i => ZMod (N i)) k C A kg mem
  have sz i : (A i).card=k i := (mem_powersetCard.mp (mem_filter.mp (mem i)).1).2
  have kn i : k i≤(N i).val := (sz i).symm.trans_le ((card_le_univ (A i)).trans_eq (ZMod.card (N i)))
  constructor
  · apply (green_iff_approximate false).mpr
    refine ⟨N,tendsto_atTop_mono kn kg,A,?_,?_⟩
    · simpa only [sz,ZMod.card] using norm.1
    · simpa only [holes,Bool.false_eq_true,ite_false,ZMod.card] using norm.2
  · simpa only [ZMod.card] using subfamily_log_limit (fun i => ZMod (N i)) k C
      (fun i => linearDefectSeeds (ZMod (N i)) (k i) C) kg
      (Eventually.of_forall fun i => ⟨A i,mem i⟩) (Eventually.of_forall fun _ => Subset.rfl)

#print axioms green_of_linear_events
end Green33AbsoluteCounting
