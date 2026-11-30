import Green51HiddenPlaneSecondMoment
import Green51BinaryHyperplanePairs
import Green51PhysicalFlatMultiplicity

/-! # Sharp separation bounds for sampling one hidden surviving hyperplane -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats
open scoped Classical Pointwise
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty I] [Nonempty V]

theorem no_vote (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=m) (size : Fintype.card V=2*m) :
    1-(Fintype.card I:ℝ)/(2:ℝ)^h≤ unsupported (fun a : Fin h → V => likelihood s a) := by
  let W := Fin h → V
  let S := (univ : Finset W).filter (fun a => (votes s a).card≠0)
  let T := (univ : Finset W).filter (fun a => likelihood s a=0)
  have z (a : W) : likelihood s a=0 ↔ (votes s a).card=0 := by
    simp [likelihood,Fintype.card_ne_zero]
  have cars : S.card+T.card=Fintype.card W := by
    have ct := card_filter_add_card_filter_not (s:=(univ : Finset W)) (fun a => (votes s a).card≠0)
    simpa [S,T,z] using ct
  have cover : S.card≤∑ a : W,(votes s a).card := by
    calc
      _ = ∑ a∈S,1 := by simp
      _ ≤ ∑ a∈S,(votes s a).card := sum_le_sum (fun a ha => Nat.pos_of_ne_zero (mem_filter.mp ha).2)
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [first_votes] at cover
  simp only [half,sum_const,card_univ,nsmul_eq_mul] at cover
  have pop : Fintype.card W=2^h*m^h := by simp [W,Fintype.card_fun,size,mul_pow]
  have c : (S.card:ℝ)+(T.card:ℝ)=(2:ℝ)^h*(m:ℝ)^h := by exact_mod_cast cars.trans pop
  have b : (S.card:ℝ)≤(Fintype.card I:ℝ)*(m:ℝ)^h := by exact_mod_cast cover
  have mp : 0< m := by have := Fintype.card_pos (α:=V);omega
  change _≤(T.card:ℝ)/(Fintype.card W:ℝ)
  rw [pop]
  push_cast
  field_simp
  nlinarith only [c,b,mul_le_mul_of_nonneg_left b (show 0≤(2:ℝ)^h by positivity)]

theorem likelihood_lower (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=m) (size : Fintype.card V=2*m) :
    1-(Fintype.card I:ℝ)/(2:ℝ)^h≤ variation (fun a : Fin h → V => likelihood s a) :=
  (no_vote h m s half size).trans (support_lower _ (unit_mean h m s half size))

noncomputable def surviving {d : ℕ} (A : Finset (Cube d)) := (flatFamily d 1).filter fun S => S⊆A+A

noncomputable def distance {d : ℕ} (h : ℕ) (A : Finset (Cube d)) :=
  variation (fun a : Fin h → Cube d => likelihood (fun i : ↥(surviving A) => i.val) a)

theorem physical_bounds {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) (pos : 0< contained 1 A) :
    1-(contained 1 A:ℝ)/(2:ℝ)^h≤ distance h A ∧
      4*(distance h A)^2≤((2:ℝ)^h-1)/(contained 1 A:ℝ) := by
  let I := ↥(surviving A)
  let s := fun i : I => i.val
  have num : Fintype.card I=contained 1 A := Fintype.card_coe ..
  letI : Nonempty I := Fintype.card_pos_iff.mp (num ▸ pos)
  have size : Fintype.card (Cube (n+2))=4*2^n := by simp [Cube,Fintype.card_fun,ZMod.card,pow_add];ring
  have half (i : I) : (s i).card=2*2^n := by
    obtain ⟨f,hf,y,eqn⟩ := mem_family.mp (mem_filter.mp i.property).1
    rw [show s i=fibre f y from eqn.symm,onto_size f hf,show n+2-1=n+1 by omega,pow_succ,Nat.mul_comm]
  have cross (i j : I) (ne : i≠j) : (s i∩s j).card≤2^n := quarter_hyperplanes
    (mem_filter.mp i.property).1 (mem_filter.mp j.property).1 (fun e => ne (Subtype.ext e))
  have low := likelihood_lower h (2*2^n) s half (by omega : Fintype.card (Cube (n+2))=2*(2*2^n))
  have high := variation_bound h (2^n) s half size cross
  dsimp only [s,I] at low high
  unfold distance
  refine ⟨?_,?_⟩
  · convert low using 1 <;> first | rw [←num] | rfl
  · convert high using 1 <;> first | rw [←num] | rfl

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.no_vote
#print axioms Green51HiddenFlatSampling.likelihood_lower
#print axioms Green51HiddenFlatSampling.physical_bounds
