import ThetaHaarEventApproximation
import ThetaAtomDepartureTest

/-! Borel event indicators change by a vanishing Haar L¹ error under a moving prime flip. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrimeFlipEventStability
open ThetaHaarEventApproximation ThetaProfiniteUnits ThetaPrimeCoordinateFlip ThetaPrimeCoordinateCoupling ThetaPrimeAmplitudeLimit

lemma translate {f c : G → ℝ} (t : G) (I : Integrable (fun x => |f x-c x|) haar)
    (fixed : ∀ x,c (t*x)=c x) :
    (∫ x,|f x-f (t*x)| ∂haar)≤(∫ x,|f x-c x| ∂haar)+(∫ x,|f x-c x| ∂haar) := by
  let err := fun x => |f x-c x|
  have J : Integrable (fun x => err (t*x)) haar :=
    (measurePreserving_mul_left haar t).integrable_comp_of_integrable (g:=err) I
  have B (x : G) : |f x-f (t*x)|≤err x+err (t*x) := by
    change _≤|f x-c x|+|f (t*x)-c (t*x)|
    rw [fixed x,abs_sub_comm (f (t*x))]
    exact abs_sub_le ..
  calc _ ≤ ∫ x,err x+err (t*x) ∂haar := integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg (f x-f (t*x)))
          ((show Integrable err haar from I).add J) (ae_of_all _ B)
       _ = _ := by rw [integral_add (show Integrable err haar from I) J,integral_mul_left_eq_self err t]

lemma fixed {T p : ℕ} (hp : p.Prime) (H : T.factorial<p) (g : ℕ → ℝ) (x : G) :
    cylinder T g (flip hp*x)=cylinder T g x := by
  have nd : ¬p∣T.factorial := fun h => H.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) h)
  unfold ThetaProfiniteUnits.cylinder
  rw [map_mul,projection_eq,outside hp _ nd,one_mul]

theorem original {A : Set G} (hA : MeasurableSet A) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p : ℕ in primes, (∫ x,|flag A x-flag A (translation p*x)| ∂haar)≤ε := by
  obtain ⟨T,g,_,_,near⟩ := ThetaHaarEventApproximation.approximate hA (half_pos he)
  have I : Integrable (fun x => |flag A x-cylinder T g x|) haar := ((integrable hA).sub
    ((continuous_cylinder T g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).abs
  rw [primes,eventually_inf_principal]
  filter_upwards [eventually_gt_atTop T.factorial] with p H hp
  rw [translation,dif_pos hp]
  exact (translate (f:=flag A) (c:=cylinder T g) (flip hp) I (fixed hp H g)).trans ((add_le_add near near).trans_eq (add_halves ε))

#print axioms original
end Arxiv.«2501.03234».ThetaPrimeFlipEventStability
