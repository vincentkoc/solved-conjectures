import Green51RareCircuitEnergy
import Green51HyperplanePopularityScale

/-! # A finite numerical test for a hyperplane of popular sums -/

open scoped Pointwise

open Finset Green50Downsets Green53ParityThreshold Green51GirthFrame Green51PopularLayers Module
open scoped Classical
namespace Green51PopularHyperplanes

theorem alternative {n m : ℕ} (A : Finset (Cube n)) (half : 2^n≤2*A.card) :
    (∃ H : Submodule F (Cube n), (H : Set (Cube n))⊆↑(frequent A m) ∧ n≤finrank F H+1) ∨
    ∃ g : ℕ, 0<g ∧ g≤n+1 ∧ 2^n≤g*(2*m) ∧
    3*(2^n)^2≤g*(2*m)*2^n+2*g*2^(n+1-g)*(2*m)^2 := by
  let D := (frequent A m)ᶜ
  rcases choose_circuit D with ⟨f,works⟩ | ⟨C,c⟩
  · left
    refine ⟨f.ker,?_,?_⟩
    · intro z hz
      by_contra missing
      exact zero_ne_one (LinearMap.mem_ker.mp hz ▸ works z (mem_compl.mpr missing))
    · have rank := f.finrank_range_add_finrank_ker
      have cap := Submodule.finrank_le f.range
      rw [finrank_self] at cap
      rw [finrank_fin_fun] at rank
      omega
  · right
    have rare d (hd : d∈C) : (representatives A d).card≤ m := by simpa [D,frequent] using c.1 hd
    have rank := circuit_rank c
    have cap := Submodule.finrank_le (Submodule.span F (C : Set (Cube n)))
    rw [finrank_fin_fun] at cap
    obtain ⟨i,hi⟩ := c.2.1
    refine ⟨C.card,by omega,by omega,?_,circuit_energy A half c rare⟩
    have odd := odd_pairs A C half c.2.1 c.2.2.1
    have bound := sum_le_sum rare
    simp only [sum_const,nsmul_eq_mul] at bound
    calc _ ≤ 2 * ∑ d ∈ C, (representatives A d).card := odd
         _ ≤ 2*(C.card*m) := Nat.mul_le_mul_left 2 bound
         _ = _ := by ring

theorem scaled_bound {N g q L K : ℕ} (gn : 0<g) (len : 0<L)
    (small : q*L<N) (slack : g*(L+2*K)≤3*L^2)
    (energy : 3*N^2≤g*q*N+2*g*K*q^2) : False := by
  have pp : 0<N := by omega
  have h1 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left small gn) (Nat.mul_pos pp len)
  have h2 := Nat.mul_le_mul_left (2*g*K) (Nat.pow_le_pow_left small.le 2)
  have h3 := Nat.mul_le_mul_right (N^2) slack
  have cycle : 3*N^2*L^2 < 3*N^2*L^2 := calc
    _ ≤ (g*q*N+2*g*K*q^2)*L^2 := Nat.mul_le_mul_right _ energy
    _ = g*(q*L)*(N*L)+2*g*K*(q*L)^2 := by ring
    _ < g*N*(N*L)+2*g*K*N^2 := Nat.add_lt_add_of_lt_of_le h1 h2
    _ = g*(L+2*K)*N^2 := by ring
    _ ≤ _ := by nlinarith only [h3]
  exact (Nat.lt_irrefl _) cycle

theorem effective_denominator {n m L : ℕ} (A : Finset (Cube n)) (half : 2^n≤2*A.card)
    (pos : 0<L) (small : (2*m)*L<2^n) (slack : (n+1)*(L+2*2^(n-L))≤3*L^2) :
    ∃ H : Submodule F (Cube n), (H : Set (Cube n))⊆↑(frequent A m) ∧ n≤finrank F H+1 := by
  rcases alternative A half with ans | ⟨g,gp,cap,lower,energy⟩
  · exact ans
  have lg : L<g := by
    by_contra! h
    have t := Nat.mul_le_mul_right (2*m) h
    rw [Nat.mul_comm L] at t
    omega
  have extra := Nat.pow_le_pow_right (by decide : 0<2) (show n+1-g≤n-L by omega)
  exact (scaled_bound gp pos small ((Nat.mul_le_mul cap (Nat.add_le_add_left (Nat.mul_le_mul_left 2 extra) L)).trans slack) energy).elim

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.alternative
#print axioms Green51PopularHyperplanes.scaled_bound
#print axioms Green51PopularHyperplanes.effective_denominator
