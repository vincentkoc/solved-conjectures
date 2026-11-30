import Green51BinaryGraphAvoidance
import Green51AvoidanceTupleMoments
import Green53UniformLinearTests

/-! # Finite first moment for every affine quotient fibre -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Module Green53BasisHoles
open scoped Classical

noncomputable def fibre {d r : ℕ} (f : Hom d r) (v : Cube r) :=
  univ.filter fun x => f x=v

def avoidsFlat {d : ℕ} (r : ℕ) (D : Finset (Cube d)) : Prop :=
  ∃ f : Hom d r,Function.Surjective f ∧ ∃ v : Cube r,∀ x∈D,f x≠v

theorem onto_size {d r : ℕ} (f : Hom d r) (onto : Function.Surjective f) (v : Cube r) :
    (fibre f v).card=2^(d-r) := by
  have h := Green53MedianQuotientThreshold.linear_fibres f onto v
  have rank : finrank (ZMod 2) f.range=r := by
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun]
  simp only [←Nat.card_eq_fintype_card,kernel_count,rank] at h
  convert h using 1
  apply congrArg Finset.card
  ext x
  simp [fibre]

theorem fibre_trial_clear {n r : ℕ} (f : Hom (n+r) r) (onto : Function.Surjective f) (v : Cube r) :
    ((fibre f v)ᶜ.card:ℝ)=(2:ℝ)^(n+r)*(1-1/(2:ℝ)^r) := by
  have eq := card_add_card_compl (fibre f v)
  rw [onto_size f onto,show n+r-r=n by omega,show Fintype.card (Cube (n+r))=2^(n+r) by simp [Cube,Fintype.card_fun,ZMod.card]] at eq
  have h := congrArg (Nat.cast : ℕ → ℝ) eq
  push_cast at h
  rw [pow_add] at h ⊢
  field_simp
  nlinarith

theorem upper_iid (n r k : ℕ) :
    ((univ.filter (fun a : Fin k → Cube (n+r) => avoidsFlat r (univ.image a))).card:ℝ)≤
      (2:ℝ)^(r*(n+r))*(2:ℝ)^r*((2:ℝ)^(n+r)*(1-1/(2:ℝ)^r))^k := by
  classical
  have safe : 0≤1-1/(2:ℝ)^r := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  let Q := (univ : Finset (Hom (n+r) r)).filter (fun f : Hom (n+r) r => Function.Surjective f)
  let Z := univ.filter (fun a : Fin k → Cube (n+r) => avoidsFlat r (univ.image a))
  have sub : Z⊆Q.biUnion (fun f => univ.biUnion fun v : Cube r => clean k (fibre f v)) := by
    intro a ha
    obtain ⟨f,hf,v,hv⟩ := (mem_filter.mp ha).2
    refine mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩,mem_biUnion.mpr ⟨v,mem_univ _,?_⟩⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_compl.mpr fun h => hv (a i) (mem_image_of_mem a (mem_univ _)) ((mem_filter.mp h).2)
  have h : Z.card ≤ ∑ f∈Q,∑ v : Cube r,(clean k (fibre f v)).card :=
    (card_le_card sub).trans ((card_biUnion_le).trans (sum_le_sum fun f _ => card_biUnion_le))
  have cast := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at cast
  change (Z.card:ℝ)≤_
  apply cast.trans
  have each (f : Hom (n+r) r) (hf : f∈Q) (v : Cube r) :
      ((clean k (fibre f v)).card:ℝ)=((2:ℝ)^(n+r)*(1-1/(2:ℝ)^r))^k := by
    rw [tuple_count,Nat.cast_pow,fibre_trial_clear f (mem_filter.mp hf).2]
  calc
    _ = ∑ f∈Q,∑ _v : Cube r, ((2:ℝ)^(n+r)*(1-1/(2:ℝ)^r))^k :=
      sum_congr rfl fun f hf => sum_congr rfl fun v _ => each f hf v
    _ = (Q.card:ℝ)*((2:ℝ)^r*((2:ℝ)^(n+r)*(1-1/(2:ℝ)^r))^k) := by
      simp [Cube,Fintype.card_fun,ZMod.card]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have c := card_le_card (filter_subset (fun f : Hom (n+r) r => Function.Surjective f) (univ : Finset (Hom (n+r) r)))
      simpa [Q,map_count] using (Nat.cast_le (α:=ℝ)).mpr c

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.onto_size
#print axioms Green51FixedCodimensionFlats.fibre_trial_clear
#print axioms Green51FixedCodimensionFlats.upper_iid
