import Erdos722MarkedPoissonComparison

/-! An event may be forced by one of two different orbit shapes. Test functions
can see the whole relabelling, so that the same statistic can count both shapes. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson PoissonOverlap GlobalOverlap BlockRefinements
open scoped Classical
noncomputable section

theorem incidence_test {Ω I J : Type*} [Fintype Ω] [DecidableEq J] (P : Finset I) (T : Finset J)
    (obs : Ω → I → J) (F : Ω → ℝ) :
    (∑ i∈P,∑ j∈T,∑ w : Ω,if obs w i=j then F w else 0) =
      ∑ w : Ω,((P.filter (fun i => obs w i∈T)).card:ℝ)*F w := by
  simp_rw [sum_comm (s:=T) (t:=univ)]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [sum_ite_eq]
  rw [←sum_filter,sum_const,nsmul_eq_mul]

theorem forcing_test {Ω I J : Type*} [Fintype Ω] [DecidableEq J] (P : Finset I) (T : Finset J)
    (obs : Ω → I → J) (force : I → J → Ω → Ω) (C : ℝ)
    (total : ∀ i∈P,∀ j∈T,∀ F : Ω → ℝ, (∑ w : Ω,F (force i j w))=
      C*∑ w : Ω,if obs w i=j then F w else 0) (F : Ω → ℝ) :
    (∑ i∈P,∑ j∈T,∑ w : Ω,F (force i j w))=
      C*∑ w : Ω,((P.filter (fun i => obs w i∈T)).card:ℝ)*F w := by
  rw [←incidence_test]
  simp only [mul_sum]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    simpa only [mul_sum] using total i hi j hj F

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem marked_test_function {P Q : Finset (Finset X × Finset X)} {a b i : ℕ}
    (src : ∀ s∈P,s.1.card=a ∧ s.2.card=b ∧ (s.2∩s.1).card=i)
    (dst : ∀ t∈Q,t.1.card=a ∧ t.2.card=b ∧ (t.2∩t.1).card=i) (F : Perm X → ℝ) :
    (∑ s∈P,∑ t∈Q,∑ g : Perm X,F (forceMarked s.1 s.2 t.1 t.2 g))=
      (pairOrbitCount (Fintype.card X) a b i:ℝ)*∑ g : Perm X,(markedCount P Q g:ℝ)*F g := by
  apply forcing_test P Q (fun g s => (s.1.map g.toEmbedding,s.2.map g.toEmbedding))
    (fun s t => forceMarked s.1 s.2 t.1 t.2)
  intro s hs t ht f
  obtain ⟨sa,sb,si⟩ := src s hs
  obtain ⟨ta,tb,ti⟩ := dst t ht
  rw [marked_force_total sa sb ta tb si ti f]
  congr 1
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext g
  simp [pairFibre,imageFibre,Prod.ext_iff]

#print axioms incidence_test
#print axioms forcing_test
#print axioms marked_test_function
end
end Erdos722.PrescribedInvolution
