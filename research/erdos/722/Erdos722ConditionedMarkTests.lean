import Erdos722ProtectedPermutationEvents

/-! A test depending on the images of two sets is a disjoint union of marked
fibres. Its entire ordinary first moment survives the additional conditioning. -/
namespace Erdos722.ResilientOrbits
open Finset Equiv CriticalOrbitPacking PoissonOverlap OddRegularPoisson
open scoped Classical
noncomputable section
variable {X I J : Type*} [DecidableEq X] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]

def testLabels (a : Mark X) (R : Mark X → Prop) : Finset (Perm X) :=
  univ.filter fun g => R (mapped g a)

omit [Fintype X] in
theorem map_profile (a : Mark X) (g : Perm X) : profile (mapped g a)=profile a := by
  simp [profile,mapped,←map_inter]

theorem full_fibre_charge {a b : Mark X} (shape : profile a=profile b) :
    (Fintype.card (Perm X):ℝ)*cost a=(univ.filter (fun g : Perm X => mapped g a=b)).card := by
  have hs : a.1.card=b.1.card ∧ a.2.card=b.2.card ∧ (a.2∩a.1).card=(b.2∩b.1).card := by
    simpa [profile] using shape
  have h := marked_force_total rfl rfl hs.1.symm hs.2.1.symm rfl hs.2.2.symm (fun _ => (1:ℝ))
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have fibre : pairFibre a.1 b.1 a.2 b.2=univ.filter (fun g : Perm X => mapped g a=b) := by
    ext g
    simp [pairFibre,imageFibre,mapped,Prod.ext_iff]
  rw [fibre] at h
  rw [cost,←div_eq_mul_inv,div_eq_iff (by exact_mod_cast (orbitSize_pos a).ne')]
  rw [mul_comm]
  exact h

theorem sum_test_fibres (a : Mark X) (R : Mark X → Prop) (w : Perm X → ℝ) :
    ∑ b∈(testLabels a R).image (fun g => mapped g a),
      (∑ g∈univ.filter (fun g : Perm X => mapped g a=b),w g)=∑ g∈testLabels a R,w g := by
  let E := testLabels a R
  have h (b : Mark X) (hb : b∈E.image (fun g => mapped g a)) :
      univ.filter (fun g : Perm X => mapped g a=b)=E.filter (fun g => mapped g a=b) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have hR := (mem_filter.mp hu).2
    ext g
    simp only [mem_filter,mem_univ,true_and,E,testLabels]
    exact ⟨fun he => ⟨he.symm ▸ hR,he⟩,And.right⟩
  refine (sum_congr rfl (fun b hb => congrArg (fun U : Finset (Perm X) => ∑ g∈U,w g) (h b hb))).trans ?_
  exact sum_fiberwise_of_maps_to (fun g hg => mem_image_of_mem (fun v => mapped v a) hg) _

theorem transfer_mark_test (P Q : I → Mark X) (same : ∀ i,profile (P i)=profile (Q i))
    (load : ∀ i,(∑ j∈near P Q i,2*cost (P j))≤1/2) (S : Finset I)
    (a : Mark X) (R : Mark X → Prop) {η : ℝ} (lt : η<1)
    (adj : ∀ b,profile a=profile b → R b → (∑ i∈neighbours P Q a b,2*cost (P i))≤η) :
    (Fintype.card (Perm X):ℝ)*(1-η)*(∑ g∈testLabels a R,allowed P Q S g) ≤
      (testLabels a R).card * mass P Q S := by
  let E := testLabels a R
  let U := E.image (fun g => mapped g a)
  have term (b : Mark X) (hb : b∈U) :
      (Fintype.card (Perm X):ℝ)*(1-η)*(∑ g∈univ.filter (fun g : Perm X => mapped g a=b), allowed P Q S g) ≤
      (∑ g∈univ.filter (fun g : Perm X => mapped g a=b),(1:ℝ))*mass P Q S := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have sh := (map_profile a u).symm
    have h := relative_hit P Q same load S sh lt (adj _ sh (mem_filter.mp hu).2)
    rw [hitMass_sum,←sum_filter] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card (Perm X)))
    rw [←mul_assoc,←mul_assoc,full_fibre_charge sh] at h'
    simpa using h'
  have total := sum_le_sum term
  rw [←mul_sum,←sum_mul,sum_test_fibres,sum_test_fibres] at total
  simpa using total

theorem avoid_mark_tests (P Q : I → Mark X) (A : J → Mark X) (R : J → Mark X → Prop)
    (same : ∀ i,profile (P i)=profile (Q i)) (low : ∀ i,2*cost (P i)<1)
    (load : ∀ i,(∑ l∈near P Q i,2*cost (P l))≤1/2) {η : ℝ} (lt : η<1)
    (adj : ∀ j b,profile (A j)=profile b → R j b →
      (∑ i∈neighbours P Q (A j) b,2*cost (P i))≤η)
    (budget : (∑ j,((testLabels (A j) (R j)).card : ℝ))<(Fintype.card (Perm X):ℝ)*(1-η)) :
    ∃ g : Perm X,(∀ i,mapped g (P i)≠Q i) ∧ ∀ j,¬R j (mapped g (A j)) := by
  obtain ⟨σ,hσ⟩ := exists_avoiding_marks P Q same low load
  have pos : 0<mass P Q univ := by
    apply sum_pos'
    · intro g _
      dsimp [allowed]
      split <;> norm_num
    · exact ⟨σ,mem_univ _,by simp [allowed,hσ]⟩
  by_contra! fail
  have cover (g : Perm X) : allowed P Q univ g≤∑ j : J,if R j (mapped g (A j)) then allowed P Q univ g else 0 := by
    have nn : 0≤allowed P Q univ g := by unfold allowed;split <;> norm_num
    by_cases ok : ∀ i,mapped g (P i)≠Q i
    · obtain ⟨j,hj⟩ := fail g ok
      have h := single_le_sum (s:=univ) (f:=fun j : J => if R j (mapped g (A j)) then allowed P Q univ g else 0)
        (fun j _ => by split <;> simp [nn]) (mem_univ j)
      simpa only [if_pos hj] using h
    · simp [allowed,ok]
  have hsum : mass P Q univ ≤ ∑ j,∑ g∈testLabels (A j) (R j),allowed P Q univ g := by
    simp only [testLabels,sum_filter]
    rw [sum_comm]
    exact sum_le_sum (fun g _ => cover g)
  have scale := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (Nat.cast_nonneg (Fintype.card (Perm X))) (sub_nonneg.mpr lt.le))
  have cap := sum_le_sum (s:=(univ : Finset J))
    (fun j _ => transfer_mark_test P Q same load univ (A j) (R j) lt (adj j))
  rw [←mul_sum,←sum_mul] at cap
  exact ((mul_lt_mul_of_pos_right budget pos).not_ge (scale.trans cap))

#print axioms avoid_mark_tests
#print axioms full_fibre_charge
#print axioms sum_test_fibres
#print axioms transfer_mark_test
end
end Erdos722.ResilientOrbits
