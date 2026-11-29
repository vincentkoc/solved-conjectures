import Green51SpanningCircuitEnergy

/-! # A single direction accounts for most errors on each near-extremal spanning circuit -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularHyperplanes Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51CircuitQuantization

theorem weighted_total {h : ℕ} (A C : Finset (Cube h)) :
    ∑ χ : Dual F (Cube h), (zeros C χ).card*(coefficient (signOf A) χ)^2 = (total A C:ℝ)*2^h := by
  rw [weighted_zeros]
  simp_rw [failure_mass]
  simp [total,sum_mul]

theorem local_bound {h : ℕ} (A : Finset (Cube h)) {C D : Finset (Cube h)} (c : ShortestOddCircuit D C)
    (full : Submodule.span F (C : Set (Cube h))=⊤) {M : ℕ} (cap : ∀ d∈C,(errors A d 1).card≤M) :
    3*(2^h)^2 ≤ 2^h*total A C+2*M*total A C := by
  let w (χ : Dual F (Cube h)) : ℝ := (coefficient (signOf A) χ)^2
  let P := univ.filter (fun χ : Dual F (Cube h) => (zeros C χ).card=1)
  have point (χ : Dual F (Cube h)) : 3*w χ ≤ (zeros C χ).card*w χ+2*(if χ∈P then w χ else 0) := by
    obtain ⟨k,hk⟩ := odd_zeros c χ
    by_cases one : (zeros C χ).card=1
    · simp [P,one]; linarith
    · have three : (3:ℝ)≤(zeros C χ).card := by exact_mod_cast (show 3≤(zeros C χ).card by omega)
      simpa [P,one] using mul_le_mul_of_nonneg_right three (sq_nonneg (coefficient (signOf A) χ))
  have join := sum_le_sum (s:=univ) (fun χ _ => point χ)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_filter] at join
  have eq : univ.filter (fun χ => χ∈P)=P := by ext χ; simp
  rw [eq] at join
  have e : ∑ χ∈P, w χ≤(M:ℝ)*total A C :=  single_energy A C full cap
  have t := weighted_total A C
  have real : 3*((2:ℝ)^h)^2≤2^h*total A C+2*M*total A C := by
    change 3* (∑ χ, (coefficient (signOf A) χ)^2) ≤ _ at join
    linarith only [join,square_mass A,e,t]
  exact_mod_cast real

theorem dominant {h : ℕ} (A : Finset (Cube h)) {C D : Finset (Cube h)} (c : ShortestOddCircuit D C)
    (full : Submodule.span F (C : Set (Cube h))=⊤) :
    ∃ d∈C, 5*2^h ≤ 3*total A C+2*(errors A d 1).card := by
  obtain ⟨j,odd⟩ := c.2.1
  have some : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨d,hd,maximal⟩ := C.exists_max_image (fun d => (errors A d 1).card) some
  refine ⟨d,hd,?_⟩
  have bound := local_bound A c full maximal
  have card : (errors A d 1).card≤2^h := by simpa [Green50Downsets.Cube,Green53ParityThreshold.F] using card_le_univ (errors A d 1)
  let N := 2^h
  let M := (errors A d 1).card
  let T := total A C
  change 3*N^2≤N*T+2*M*T at bound
  change M≤N at card
  change 5*N≤3*T+2*M
  have pos : 0<N := by dsimp [N]; positivity
  have vol : N≤T := by nlinarith [Nat.mul_le_mul_right T card]
  have comp : (T-N)*M≤(T-N)*N := Nat.mul_le_mul_left _ card
  have rt := Nat.sub_add_cancel vol
  by_contra! no
  have bad := Nat.mul_lt_mul_of_pos_left no pos
  nlinarith only [bad,bound,comp,congrArg (fun x : ℕ => x*M) rt,congrArg (fun x : ℕ => x*N) rt]

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.weighted_total
#print axioms Green51CircuitQuantization.local_bound
#print axioms Green51CircuitQuantization.dominant
