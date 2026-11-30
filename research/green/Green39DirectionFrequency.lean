import Green39MarkedWindowLaw

/-! # Concentration from one- and two-direction gap probabilities -/

open Finset Real Green39WeightedSubsetAverage Green39ForcedBernoulliSampling Green39IndependentHitting
open scoped Classical

namespace Green39DirectionFrequency

variable {X I : Type*} [Fintype X] [DecidableEq X] [DecidableEq I]

noncomputable def hits (D : Finset I) (P : I → Finset X → Prop) (A : Finset X) : ℝ :=
  ∑ i∈D,mark (P i A)

omit [DecidableEq X] [DecidableEq I] in
private theorem exchange_sum (D : Finset I) (p q : ℝ) (f : I → Finset X → ℝ) :
    avg p q univ (fun A => ∑ i∈D,f i A) = ∑ i∈D,avg p q univ (f i) := by
  unfold avg;simp_rw [mul_sum];rw [sum_comm]

private theorem mass_le_one {p q : ℝ} (pp : 0≤p) (qq : 0≤q) (norm : p+q=1) (P : Finset X → Prop) :
    avg p q univ (fun A => mark (P A))≤1 := by
  rw [←constant norm (univ : Finset X) 1]
  apply avg_mono pp qq
  intro A _
  unfold mark;split <;> norm_num

theorem moments (D : Finset I) (P : I → Finset X → Prop) (bad : I → Finset I) {p q : ℝ}
    (pp : 0≤p) (qq : 0≤q) (norm : p+q=1) {a b : ℝ} (bp : 0≤b) (K : ℕ)
    (few : ∀ i∈D,(bad i).card≤K)
    (single : ∀ i∈D, a≤avg p q univ (fun A => mark (P i A)))
    (pair : ∀ i∈D,∀ j∈D,j∉bad i → avg p q univ (fun A => mark (P i A ∧ P j A))≤b) :
    D.card*a ≤ avg p q univ (hits D P) ∧
      avg p q univ (fun A => (hits D P A)^2) ≤ D.card*(D.card*b+K) := by
  constructor
  · unfold hits;rw [exchange_sum]
    simpa using sum_le_sum single
  · have expand (A : Finset X) : (hits D P A)^2=∑ i∈D,∑ j∈D,mark (P i A ∧ P j A) := by
      unfold hits;rw [pow_two,sum_mul]
      apply sum_congr rfl;intro i hi;rw [mul_sum]
      apply sum_congr rfl;intro j hj
      by_cases a : P i A <;> by_cases b : P j A <;> simp [mark,a,b]
    simp_rw [expand,exchange_sum]
    apply (sum_le_sum (g:=fun _ => (D.card:ℝ)*b+K) ?_).trans_eq (by simp only [sum_const,nsmul_eq_mul])
    intro i hi
    have term (j) (hj : j∈D) :
        avg p q univ (fun A => mark (P i A ∧ P j A)) ≤ b+(if j∈bad i then 1 else 0) := by
      by_cases yes : j∈bad i
      · rw [if_pos yes]
        linarith only [mass_le_one pp qq norm (fun A => P i A ∧ P j A),bp]
      · simpa [yes] using pair i hi j hj yes
    have h := sum_le_sum term
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
    have card : (D.filter (·∈bad i)).card ≤ K := (card_le_card
      (show D.filter (·∈bad i) ⊆ bad i from fun j hj => (mem_filter.mp hj).2)).trans (few i hi)
    exact h.trans (add_le_add le_rfl (Nat.cast_le.mpr card))

omit [DecidableEq I] in
theorem mse (D : Finset I) (P : I → Finset X → Prop) {p q g u v : ℝ}
    (norm : p+q=1) (gp : 0≤g)
    (mean : D.card*(g-u)≤avg p q univ (hits D P))
    (second : avg p q univ (fun A => (hits D P A)^2)≤(D.card:ℝ)^2*(g^2+v)) :
    avg p q univ (fun A => (hits D P A-D.card*g)^2) ≤ (D.card:ℝ)^2*(v+2*g*u) := by
  let z := (D.card:ℝ)*g
  have eq (A) : (hits D P A-z)^2 = 1*(hits D P A)^2+(-2*z*hits D P A+z^2*1) := by ring
  change avg p q univ (fun A => (hits D P A-z)^2) ≤ _
  simp_rw [eq,one_mul]
  have lin := linear p q 1 1 univ (fun A => (hits D P A)^2) (fun A => -2*z*hits D P A+z^2*1)
  simp only [one_mul] at lin
  rw [lin,linear,constant norm]
  have scale := mul_le_mul_of_nonneg_left mean (show 0≤2*z by dsimp [z];positivity)
  dsimp [z] at *
  linarith only [second,scale]

#print axioms moments
#print axioms mse

end Green39DirectionFrequency
