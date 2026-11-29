import Green33LongShiftCertificate
import Green33OddResidualQuotient

/-! The ordered common-sum mass after removing small fibers and short shifts. -/
namespace Green33OddResidual
open Finset Green33LongShift Green33AsymmetricGap Green33Multiplicity Green33TranslateOverlap
open Green33BipartiteEnergy Green33ReflectionRigidity Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def active (C : Finset G) (c:G) (L:ℕ) := high C c L \ shortSums c L

theorem sum_counts (U : Finset G) : ∑ s:G,reps U s=U.card^2 := by
  simpa [reps,pow_two] using sum_card_fiberwise_eq_card_filter (U ×ˢ U) (univ:Finset G)
    (fun p:G×G => p.1+p.2)

theorem count_split (U Y : Finset G) :
    (∑ s∈Y,reps U s)+(∑ b∈U,misses U Y b)=U.card^2 := by
  let P := U ×ˢ U
  let f (p:G×G) := p.1+p.2
  have hit : (∑ s∈Y,reps U s)=(P.filter fun p => f p∈Y).card :=
    sum_card_fiberwise_eq_card_filter P Y f
  rw [hit]
  have miss : (∑ b∈U,misses U Y b)=(P.filter fun p => f p∉Y).card := by
    simp only [misses,card_eq_sum_ones,sum_filter]
    simp only [P,f,sum_product]
  rw [miss,card_filter_add_card_filter_not]
  simp [P,pow_two]

theorem trimmed_mass [IsAddCyclic G] (A : Finset G) (c:G) (L:ℕ) :
    let C := reflectedPart A c
    let U := A\C
    (∑ s:G,reps U s*reps C s)≤
      L*U.card^2+L^2*maxDifference A*U.card+∑ s∈active C c L,reps U s*reps C s := by
  let C := reflectedPart A c
  let U := A\C
  let S := active C c L
  let B := shortSums c L
  let M := maxDifference A
  have cs : C⊆A := filter_subset ..
  have point (s:G) (_:s∈univ) : reps U s*reps C s≤L*reps U s+
      (if s∈B then M*U.card else 0)+(if s∈S then reps U s*reps C s else 0) := by
    by_cases eq : s=c
    · subst s;have z : reps U c=0 := residual_zero A c
      rw [z,zero_mul];omega
    by_cases hi : L<reps C s
    · by_cases bad : s∈B
      · have cm : reps C s≤M := by
          rw [translated_core]
          apply LE.le.trans (b:=diffReps A (s-c)) (card_le_card (filter_subset_filter _ (product_subset_product cs cs)))
          exact le_sup (mem_erase.mpr ⟨sub_ne_zero.mpr eq,mem_univ _⟩)
        have um : reps U s≤U.card := by rw [←card_reflectedPart];exact card_filter_le ..
        rw [if_pos bad]
        have bound := Nat.mul_le_mul um cm
        rw [Nat.mul_comm U.card M] at bound
        omega
      · have hs : s∈S := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨eq,mem_univ _⟩,hi⟩,bad⟩
        rw [if_pos hs];omega
    · have z := Nat.mul_le_mul_left (reps U s) (le_of_not_gt hi)
      rw [Nat.mul_comm (reps U s) L] at z
      omega
  have v := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_counts,←sum_filter,←sum_filter] at v
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id] at v
  change _≤L*U.card^2+L^2*M*U.card+∑ s∈S,reps U s*reps C s
  apply v.trans
  have h := Nat.mul_le_mul_right (M*U.card) (short_card c L)
  change B.card*(M*U.card)≤L^2*(M*U.card) at h
  nlinarith only [h]

/-- An envelope that is constant on each of a target and its complement
bounds the trimmed mass in terms of the number of residual pairs missing it. -/
theorem target_envelope (U C S Y : Finset G) {D θ : ℝ} (dn : 0≤D) (tn : 0≤θ)
    (onS : ∀ s∈S,(reps C s:ℝ)≤D) (offY : ∀ s∈S,s∉Y → (reps C s:ℝ)≤θ) :
    (∑ s∈S,(reps U s:ℝ)*reps C s) ≤
      D*(∑ s∈Y,(reps U s:ℝ))+θ*(∑ b∈U,(misses U Y b:ℝ)) := by
  let y (s:G) := (reps U s:ℝ)
  have all : (∑ s∈Y,y s)+(∑ s∈univ\Y,y s)=(U.card:ℝ)^2 := by
    rw [add_comm,sum_sdiff (subset_univ Y)]
    dsimp only [y];exact_mod_cast sum_counts U
  have pair : (∑ s∈Y,y s)+(∑ b∈U,(misses U Y b:ℝ))=(U.card:ℝ)^2 := by
    dsimp only [y];exact_mod_cast count_split U Y
  have point (s:G) (hs:s∈S) : y s*(reps C s:ℝ) ≤ (if s∈Y then D*y s else θ*y s) := by
    have yn : 0≤y s := Nat.cast_nonneg _
    rw [mul_comm]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (onS s hs) yn
    · exact mul_le_mul_of_nonneg_right (offY s hs h) yn
  have z := (sum_le_sum point).trans (sum_le_univ_sum_of_nonneg (s:=S)
    (fun s => by split_ifs <;> exact mul_nonneg (by assumption) (Nat.cast_nonneg _)))
  rw [sum_ite] at z
  have diff : (univ.filter fun s:G => s∉Y)=univ\Y := by ext;simp
  simp only [filter_mem_eq_inter,univ_inter,diff,←mul_sum] at z
  have eq : (∑ s∈univ\Y,y s)=∑ b∈U,(misses U Y b:ℝ) := by linarith
  rwa [eq] at z

#print axioms sum_counts
#print axioms count_split
#print axioms trimmed_mass
#print axioms target_envelope
end Green33OddResidual
