import Green39DecreasingEventProducts
import Green39PrescribedDirectionUnion

/-! # A product upper bound for every deterministic direction catalogue -/

open Finset Real Filter Topology Green39ForcedBernoulliSampling Green39WeightedSubsetAverage
open Green39IndependentHitting Green39DirectedGapMarks Green39PrimeDirectionTails
open Green39PrimeAffineThreshold Green39PrimeGapIntensity Green39PrescribedDirectionUnion
open Green39IndependentSliceProbability Green39GapWindowScale
open scoped Classical Pointwise

namespace Green39DirectionCatalogueProduct

private theorem complement {X : Type*} [Fintype X] {s t : ℝ} (norm : s+t=1)
    (P : Finset X → Prop) : avg s t univ (fun A => mark (¬P A))=1-avg s t univ (fun A => mark (P A)) := by
  have eq := (linear s t 1 1 (univ : Finset X) (fun A => mark (P A)) (fun A => mark (¬P A))).symm
  have total := congr_avg s t (univ : Finset X) (f:=fun A => 1*mark (P A)+1*mark (¬P A))
    (g:=fun _ => (1:ℝ)) (by intro A _;by_cases yes : P A <;> simp [Green39IndependentHitting.mark,yes])
  rw [constant norm] at total
  simp only [one_mul] at eq total
  linarith only [eq,total]

theorem bernoulli {p m : ℕ} [Fact p.Prime] (D : Finset (ZMod p)) (nz : ∀ d∈D,d≠0)
    (room : m<p) {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t) :
    avg s t univ (fun A => mark (succeeds D m A)) ≤ 1-(1-exp (-(p*(s*t^m))))^D.card := by
  let E := fun (d : ZMod p) (A : Finset (ZMod p)) => A+progression d m=univ
  let P := fun (d : ZMod p) (A : Finset (ZMod p)) => ¬E d A
  let g := exp (-(p*(s*t^m)))
  have g1 : g≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have down (d : ZMod p) {A B : Finset (ZMod p)} (sub : A⊆B) (bad : P d B) : P d A := by
    intro win;apply bad
    exact eq_univ_of_forall (fun x => (add_subset_add sub (Subset.rfl : progression d m⊆progression d m)) (win ▸ mem_univ x))
  have singles (d : ZMod p) (hd : d∈D) : 1-g≤avg s t univ (fun A => mark (P d A)) := by
    rw [show avg s t univ (fun A => mark (P d A))=1-avg s t univ (fun A => mark (E d A)) from complement norm (E d)]
    exact sub_le_sub_left (Green39AllDirectionsVacancy.one_direction norm sp tp room d (nz d hd)) 1
  have combined := (prod_le_prod (s:=D) (f:=fun _ => 1-g) (fun _ _ => sub_nonneg.mpr g1) singles).trans
    (Green39DecreasingEventProducts.product norm sp tp P down D)
  have all (A : Finset (ZMod p)) : (∀ d∈D,P d A) ↔ ¬succeeds D m A := by simp [P,E,Green39PrescribedDirectionUnion.succeeds]
  simp only [prod_const,all,complement norm] at combined
  change _ ≤ 1-(1-g)^D.card
  linarith only [combined]

theorem uniform (c : ℝ) : ∀ᶠ p : Prime in atTop,∀ (D : Finset (ZMod p.val)),
    (∀ d∈D,d≠0) → Green39PrescribedDirectionUnion.probability p c D ≤
      1-(1-centre 1 c 1 p)^D.card+16/(J p:ℝ)^6 := by
  filter_upwards [admissible (γ:=1) le_rfl c 1] with p ⟨two,_,room,_⟩ D nz
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let m := width 1 c p
  have inc {A B : Finset (ZMod p.val)} (sub : A⊆B) : succeeds D m A → succeeds D m B := by
    rintro ⟨d,hd,full⟩
    exact ⟨d,hd,eq_univ_of_forall (fun x =>
      (add_subset_add sub (Subset.rfl : progression d m⊆progression d m)) (full ▸ mem_univ x))⟩
  obtain ⟨sp,tp,upper⟩ := Green39ExactDirectionTail.upper_sample (p:=p.val) rfl two (succeeds D m) (fun _ _ sub => inc sub)
  exact upper.trans (add_le_add (bernoulli D nz room (by ring) sp tp) le_rfl)

#print axioms bernoulli
#print axioms uniform

end Green39DirectionCatalogueProduct
