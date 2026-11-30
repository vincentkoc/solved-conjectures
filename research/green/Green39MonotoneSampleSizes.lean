import Green39BernoulliSliceComparison
import Green39ForcedBernoulliSampling

/-! # Monotonicity and binomial mixing of exact-size sampling probabilities -/

open Finset Real Green39SliceExtensions Green39ModalSliceMass Green39IndependentSliceProbability
open Green39WeightedSubsetAverage Green39IndependentHitting
open scoped Classical

namespace Green39MonotoneSampleSizes

variable {X : Type*} [Fintype X]

theorem step (P : Finset X → Prop) (up : ∀ A B, A⊆B → P A → P B) {j : ℕ}
    (fit : j<Fintype.card X) : chance P j ≤ chance P (j+1) := by
  classical
  let N := Fintype.card X
  have count := count_step P j (N-j) (by
    intro A ha
    have ok := mem_good.mp ha
    have sub : Aᶜ ⊆ extend P A := by
      intro x hx;exact mem_extend.mpr ⟨mem_compl.mp hx,up A _ (subset_insert ..) ok.2⟩
    simpa only [card_compl,ok.1,N] using card_le_card sub)
  have den : 0<(N.choose j:ℝ) := by exact_mod_cast Nat.choose_pos fit.le
  have den' : 0<(N.choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos fit
  have scale : (N.choose (j+1):ℝ)*((j+1:ℕ):ℝ)=(N.choose j:ℝ)*((N-j:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N j
  have bound : ((good P j).card:ℝ)*((N-j:ℕ):ℝ)≤((good P (j+1)).card:ℝ)*((j+1:ℕ):ℝ) := by exact_mod_cast count
  unfold chance
  apply (div_le_div_iff₀ den den').mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<((j+1:ℕ):ℝ) by positivity)
  calc
    _ = ((good P j).card:ℝ)*(N.choose j)*((N-j:ℕ):ℝ) := by rw [mul_assoc,scale];ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right bound den.le]

theorem mono (P : Finset X → Prop) (up : ∀ A B,A⊆B → P A → P B) {a b : ℕ}
    (ab : a≤b) (fit : b≤Fintype.card X) : chance P a≤chance P b := by
  induction b,ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b above ih => exact (ih (by omega)).trans (step P up (by omega))

theorem mix (P : Finset X → Prop) (s t : ℝ) :
    avg s t univ (fun A => mark (P A)) =
      ∑ j∈range (Fintype.card X+1),mass (Fintype.card X) s t j*chance P j := by
  classical
  let N := Fintype.card X
  let W := (univ : Finset X).powerset
  let f := fun A : Finset X => s^A.card*t^(N-A.card)*mark (P A)
  have map (A) (_ : A∈W) : A.card∈range (N+1) := mem_range.mpr (Nat.lt_succ_of_le (card_le_univ A))
  change (∑ A∈W,f A)=_
  rw [←sum_fiberwise_of_maps_to map f]
  apply sum_congr rfl;intro j hj
  have legal : j≤N := by have := mem_range.mp hj;dsimp [N];omega
  have eq : W.filter (fun A => A.card=j) = (univ : Finset X).powersetCard j := by ext A;simp [W]
  rw [eq]
  have weight : (∑ A∈(univ : Finset X).powersetCard j,f A)=
      (s^j*t^(N-j))*∑ A∈(univ : Finset X).powersetCard j,mark (P A) := by
    rw [mul_sum];apply sum_congr rfl;intro A hA
    simp only [f,(mem_powersetCard.mp hA).2]
  rw [weight]
  have card : (∑ A∈(univ : Finset X).powersetCard j,mark (P A))=((good P j).card:ℝ) := by
    simp [mark,good,sum_boole]
  rw [card]
  have nz : (N.choose j:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos legal).ne'
  change _=(N.choose j*(s^j*t^(N-j)))*((good P j).card/(N.choose j:ℝ))
  field_simp

#print axioms mono
#print axioms mix

end Green39MonotoneSampleSizes
