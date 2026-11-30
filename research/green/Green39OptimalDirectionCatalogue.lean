import Green39SampledDirectionCatalogue
import Green39PrescribedDirectionUnion

/-! # Optimal deterministic catalogues of bounded size -/

open Finset Real Filter Topology Green39IndependentSliceProbability Green39DirectedGapMarks
open Green39ExceptionalWindowPairs Green39SampledDirectionCatalogue Green39PrimeGapIntensity
open Green39PrimeDirectionTails Green39PrimeAffineThreshold Green39PrescribedDirectionUnion
open scoped Classical Pointwise

namespace Green39OptimalDirectionCatalogue

def catalogues (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  (directions p).powerset.filter fun D => D.card≤n

theorem nonempty (p : ℕ) [Fact p.Prime] (n : ℕ) : (catalogues p n).Nonempty :=
  ⟨∅,by simp [catalogues]⟩

noncomputable def best (c : ℝ) (n : Prime → ℕ) (p : Prime) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  (catalogues p.val (n p)).sup' (nonempty ..) (Green39PrescribedDirectionUnion.probability p c)

theorem attained (c : ℝ) (n : Prime → ℕ) (p : Prime) :
    ∃ D : Finset (ZMod p.val), (∀ d∈D,d≠0) ∧ D.card≤n p ∧
      best c n p=Green39PrescribedDirectionUnion.probability p c D := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨D,hd,eq⟩ := exists_mem_eq_sup' (nonempty p.val (n p)) (Green39PrescribedDirectionUnion.probability p c)
  obtain ⟨sub,sz⟩ := mem_filter.mp hd
  exact ⟨D,fun d h => (mem_erase.mp ((mem_powerset.mp sub) h)).1,sz,eq⟩

theorem unit (c : ℝ) (n : Prime → ℕ) (p : Prime) : 0≤best c n p ∧ best c n p≤1 := by
  obtain ⟨D,_,_,eq⟩ := attained c n p
  let _ : Fact p.val.Prime := ⟨p.property⟩
  rw [eq]
  let P := succeeds D (width 1 c p)
  change 0≤chance P (K p) ∧ chance P (K p)≤1
  have fit : K p≤Fintype.card (ZMod p.val) := by rw [ZMod.card];exact Nat.sqrt_le_self _
  have h := Green39SharpAffineHoles.complement_chance fit P
  have nn : 0≤chance (fun A => ¬P A) (K p) := by unfold chance;positivity
  exact ⟨by unfold chance;positivity,by linarith only [nn,h]⟩

theorem upper (c : ℝ) (n : Prime → ℕ) : ∀ᶠ p : Prime in atTop,
    best c n p ≤ n p*centre 1 c 1 p+16/(J p:ℝ)^6 := by
  filter_upwards [prime c] with p lim
  obtain ⟨D,nz,sz,eq⟩ := attained c n p
  rw [eq]
  exact (lim D nz).trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) (exp_pos _).le) le_rfl)

theorem extract (c : ℝ) (n : Prime → ℕ) (p : Prime) :
    let _ : Fact p.val.Prime := ⟨p.property⟩
    1-averageMiss p.val (K p) (width 1 c p) (n p) ≤ best c n p := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let m := width 1 c p
  let k := K p
  let L := Fin (n p) → Dir p.val
  let F := fun f : L => chance (fails f m) k
  let v := averageMiss p.val k m (n p)
  have total : ∑ f : L,F f ≤ ∑ _f : L,v := by
    have pos : 0<(Fintype.card L:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card L)
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change ∑ f : L,F f ≤ Fintype.card L*((∑ f : L,F f)/(Fintype.card L:ℝ))
    rw [mul_div_cancel₀ _ pos.ne']
  obtain ⟨f,_,small⟩ := exists_le_of_sum_le univ_nonempty total
  let D := (univ : Finset (Fin (n p))).image fun i => (f i).val
  have hd : D∈catalogues p.val (n p) := mem_filter.mpr ⟨mem_powerset.mpr (by
    intro d h;obtain ⟨i,_,rfl⟩ := mem_image.mp h;exact (f i).property),
    (card_image_le.trans_eq (by simp))⟩
  have win (A : Finset (ZMod p.val)) : (¬succeeds D m A) ↔ fails f m A := by
    simp [Green39PrescribedDirectionUnion.succeeds,D,fails]
  have fit : k≤Fintype.card (ZMod p.val) := by rw [ZMod.card];exact Nat.sqrt_le_self _
  have h := Green39SharpAffineHoles.complement_chance fit (succeeds D m)
  simp_rw [win] at h
  have upper := le_sup' (f:=Green39PrescribedDirectionUnion.probability p c) hd
  change chance (succeeds D m) k ≤ best c n p at upper
  change 1-v≤best c n p
  change chance (fails f m) k≤v at small
  linarith only [h,upper,small]

#print axioms attained
#print axioms upper
#print axioms extract

end Green39OptimalDirectionCatalogue
