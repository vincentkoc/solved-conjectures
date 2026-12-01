import Green51CubicMatrixConditioning
import Green51UniformEvaluationRows

/-! # bounding atypical leading coefficients by constant trace vectors -/

open scoped Pointwise

open Finset Green51FibreBalance Green51AdaptiveFlatIdentification
open scoped Classical

namespace Green51CubicMatrixProfile

variable {I K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

noncomputable def rowClass (t : K) (c : F) : Finset Kˣ :=
  univ.filter fun a : Kˣ => Algebra.trace F K (t/(a:K))=c

theorem row_class_size (t : K) (nt : t≠0) (c : F) :
    2*(rowClass t c).card ≤ Fintype.card K := by
  let R := univ.filter (fun x : K => (Algebra.trace F K).toAddMonoidHom x∈({c} : Finset F))
  let f (a : Kˣ) := t/(a:K)
  have inj : Function.Injective f := by
    intro a b eq
    apply Units.ext
    apply inv_injective
    apply mul_left_cancel₀ nt
    simpa only [f,div_eq_mul_inv] using eq
  have sub : (rowClass t c).map ⟨f,inj⟩ ⊆ R := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hw
    exact mem_filter.mpr ⟨mem_univ _,mem_singleton.mpr (mem_filter.mp ha).2⟩
  have cap : (rowClass t c).card ≤ R.card := card_map .. ▸ card_le_card sub
  have sz : R.card*2=Fintype.card K := by
    simpa only [R,ZMod.card,card_singleton,one_mul] using
      balanced_preimage (Algebra.trace F K).toAddMonoidHom (Algebra.trace_surjective F K) ({c} : Finset F)
  omega

noncomputable def leadingException (I K : Type*) [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K] :
    Finset (I → Kˣ) :=
  univ.filter (fun a : I → Kˣ => ∃ t : K,t≠0 ∧ ∃ c : F,∀ i,a i∈rowClass t c)

theorem exceptional_fraction (I : Type*) [Fintype I] (size : 6 ≤ Fintype.card K) :
    ((leadingException I K).card:ℝ)/Fintype.card (I → Kˣ) ≤
      2*((Fintype.card K:ℝ)-1)*(3/5:ℝ)^Fintype.card I := by
  let D := (univ : Finset K).erase 0
  let E (t : K) (c : F) := Fintype.piFinset (fun _ : I => rowClass t c)
  have sub : leadingException I K ⊆ D.biUnion (fun t => univ.biUnion (E t)) := by
    intro a ha
    obtain ⟨t,nt,c,hc⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨nt,mem_univ _⟩,
      mem_biUnion.mpr ⟨c,mem_univ _,Fintype.mem_piFinset.mpr hc⟩⟩
  have cnt : (leadingException I K).card ≤ ∑ t∈D,∑ c : F,(E t c).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun t _ => card_biUnion_le))
  let T : ℝ := Fintype.card (I → Kˣ)
  have Tpos : 0<T := by dsimp [T];exact_mod_cast Fintype.card_pos
  have bound (t : K) (nt : t≠0) (c : F) : ((E t c).card:ℝ)/T ≤ (3/5:ℝ)^Fintype.card I := by
    have h := row_class_size t nt c
    have hp : (0:ℝ)<Fintype.card Kˣ := by exact_mod_cast Fintype.card_pos
    have ur : (Fintype.card Kˣ:ℝ)=(Fintype.card K:ℝ)-1 := by
      rw [Fintype.card_units,Nat.cast_sub (by omega : 1 ≤ Fintype.card K)]
      norm_num
    have small : ((rowClass t c).card:ℝ)/Fintype.card Kˣ ≤ 3/5 := by
      rw [div_le_iff₀ hp,ur]
      have hc : 2*((rowClass t c).card:ℝ) ≤ Fintype.card K := by exact_mod_cast h
      have h6 : (6:ℝ) ≤ Fintype.card K := by exact_mod_cast size
      linarith
    simp only [E,T,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,←div_pow]
    gcongr
  have dc : (D.card:ℝ)=Fintype.card K-(1:ℝ) := by
    simp only [D,card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (by omega : 1 ≤ Fintype.card K),Nat.cast_one]
  calc
    _ ≤ (∑ t∈D,∑ c : F,((E t c).card:ℝ))/T := by
      apply div_le_div_of_nonneg_right _ Tpos.le
      exact_mod_cast cnt
    _ = ∑ t∈D,∑ c : F,((E t c).card:ℝ)/T := by simp only [Finset.sum_div]
    _ ≤ ∑ _∈D,∑ _c : F,(3/5:ℝ)^Fintype.card I := sum_le_sum fun t ht =>
      sum_le_sum fun c _ => bound t (mem_erase.mp ht).1 c
    _ = _ := by simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,dc];norm_num;ring

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.rowClass
#print axioms Green51CubicMatrixProfile.row_class_size
#print axioms Green51CubicMatrixProfile.leadingException
#print axioms Green51CubicMatrixProfile.exceptional_fraction
