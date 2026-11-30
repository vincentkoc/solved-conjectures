import Green51WeightedRemovalLoss
import Green51DeletionMomentTails
import Green51CriticalSumsetEditLaw

/-! # Simultaneous deletion estimates on a finite uniform slice -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum Green51SlicePoissonHistogram Green51RootedSumsetInfluence
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

noncomputable def deletion_deviation {n : ℕ} (A B : Finset (Cube n)) (p : ℝ) : ℝ :=
  |((A+A).card:ℝ)-(B+B).card-(A\B).card*A.card*p|

noncomputable def deletion_failures (n s H : ℕ) (lam ε : ℝ) :=
  (slice n s).filter fun A => ∃ B⊆A, (A\B).card≤H ∧ ε*(A\B).card*s < deletion_deviation A B (exp (-lam))

theorem empirical_removal {n s H : ℕ} {A B : Finset (Cube n)} (sub : B⊆A) (sz : A.card=s)
    (hw : (A\B).card≤H) {η : ℝ} (ep : 0<η) (ok : A∉reliable_failures n s)
    (regular : A∉moment_failures n s H η) :
    deletion_deviation A B (missing_density A) ≤ (A\B).card*(3*s/n)+((A\B).card:ℝ)^2+η*(A\B).card*s := by
  classical
  have mem : A∈slice n s := mem_powersetCard.mpr ⟨subset_univ _,sz⟩
  have moment : (H:ℝ)^2*(fifth A:ℝ) < η^4*(s:ℝ)^4 := by
    by_contra! bad
    exact regular (mem_filter.mpr ⟨mem,bad⟩)
  have err (x : Cube n) : |(influence A x:ℝ)-s*missing_density A| ≤ 3*s/n := by
    by_contra! bad
    apply ok
    apply mem_union_right
    refine mem_filter.mpr ⟨mem,x,?_⟩
    simpa only [missing_density,←mul_div_assoc] using bad
  have p := local_removal sub (fun x _ => err x)
  have fit := deletion_fit sub s H ep sz hw moment
  unfold deletion_deviation
  rw [sz,mul_assoc]
  exact p.trans (add_le_add_right fit _)

theorem deletion_exception {n s H : ℕ} {lam ε : ℝ} (ep : 0<ε) (dim : 3/(n:ℝ)≤ε/4)
    (wid : (H:ℝ)≤(ε/4)*s) :
    deletion_failures n s H lam ε ⊆
      (reliable_failures n s ∪ moment_failures n s H (ε/4)) ∪ sumset_failures n s lam (ε/4) := by
  classical
  intro A hA
  obtain ⟨mem,B,sub,hw,bad⟩ := mem_filter.mp hA
  by_contra outside
  have ok : A∉reliable_failures n s := fun h => outside (mem_union_left _ (mem_union_left _ h))
  have reg : A∉moment_failures n s H (ε/4) := fun h => outside (mem_union_left _ (mem_union_right _ h))
  have sharp : |missing_density A-exp (-lam)|≤ε/4 := by
    rw [missing_error]
    by_contra! large
    exact outside (mem_union_right _ (mem_filter.mpr ⟨mem,large.le⟩))
  have sz := (mem_powersetCard.mp mem).2
  have b := empirical_removal sub sz hw (show 0<ε/4 by positivity) ok reg
  let h : ℝ := (A\B).card
  let v : ℝ := (A+A).card-((B+B).card:ℝ)
  have hn : 0≤h := by dsimp [h];positivity
  have hs : 0≤h*s := by positivity
  unfold deletion_deviation at b bad
  rw [sz] at b bad
  change ε*h*s < |v-h*s*exp (-lam)| at bad
  change |v-h*s*missing_density A|≤h*(3*s/n)+h^2+ε/4*h*s at b
  have transfer := abs_add_le (v-h*s*missing_density A) (h*s*(missing_density A-exp (-lam)))
  rw [show v-h*s*missing_density A+h*s*(missing_density A-exp (-lam))=v-h*s*exp (-lam) by ring,
    abs_mul,abs_of_nonneg hs] at transfer
  have hH : h≤H := by dsimp [h];exact_mod_cast hw
  have b1 := mul_le_mul_of_nonneg_left dim hs
  have b2 := mul_le_mul_of_nonneg_left (hH.trans wid) hn
  have b3 := mul_le_mul_of_nonneg_left sharp hs
  rw [show h*((3:ℝ)*s/n)=h*s*(3/n) by ring] at b
  nlinarith only [bad,transfer,b,b1,b2,b3]

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.deletion_deviation
#print axioms Green51HereditaryEditRadius.deletion_failures
#print axioms Green51HereditaryEditRadius.empirical_removal
#print axioms Green51HereditaryEditRadius.deletion_exception
