import CunninghamJonesPellSmoothCoordinates
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Squarefree

/-! Størmer finiteness for neighbours supported on any fixed finite set of primes. -/
namespace CunninghamChain.SmoothNeighbors
open Finset Pell
noncomputable section

private theorem fixed_discriminant (valuation : PellValuationBound) (B D : ℕ) :
    ∃ K : ℕ, ∀ z : Solution₁ (D:ℤ), 1<z.x → 0≤z.y →
      (∀ p : ℕ, p.Prime → p ∣ z.y.natAbs → p≤B) → z.x.natAbs≤K := by
  classical
  by_cases possible : ∃ z : Solution₁ (D:ℤ), 1<z.x
  · obtain ⟨w,hw⟩ := possible
    have hd : 0<(D:ℤ) := by
      by_contra! h
      have zero : (D:ℤ)=0 := by omega
      have eq := w.prop
      have prod : (D:ℤ)*w.y^2=0 := mul_eq_zero.mpr (Or.inl zero)
      nlinarith only [eq,hw,prod]
    obtain ⟨g,hg⟩ := IsFundamental.exists_of_not_isSquare hd (Solution₁.d_nonsquare_of_one_lt_x hw)
    obtain ⟨N,bound⟩ := bounded_indices valuation B g hg.1 hg.2.1
    refine ⟨(range (N+1)).sup (fun i : ℕ => (g^i).x.natAbs),?_⟩
    intro z hx hy sm
    obtain ⟨i,rfl⟩ := hg.eq_pow_of_nonneg (by omega) hy
    have hi := bound i sm
    exact le_sup (f:=fun i : ℕ => (g^i).x.natAbs) (mem_range.mpr (by omega : i<N+1))
  · exact ⟨0,fun z hx => (possible ⟨z,hx⟩).elim⟩

/-- One bound works for every pair of positive consecutive integers whose
product has no prime divisor larger than B. -/
theorem bounded_neighbors_of_valuation (valuation : PellValuationBound) (B : ℕ) :
    ∃ K : ℕ, ∀ u : ℕ, (∀ p : ℕ, p.Prime → p∣u*(u+1) → p≤B) → u≤K := by
  classical
  let b := max B 2
  let Q := ∏ p ∈ b.primesLE, p
  have qp : 0<Q := prod_pos (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)
  choose cap hcap using fixed_discriminant valuation b
  refine ⟨(range (Q+1)).sup cap,?_⟩
  intro u smooth
  by_cases z : u=0
  · simp [z]
  have up := Nat.pos_of_ne_zero z
  obtain ⟨D,t,hd,ht,eq,sq⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos up (Nat.succ_pos u))
  have dd : D ∣ u*(u+1) := eq ▸ dvd_mul_left D (t^2)
  have sub : D.primeFactors ⊆ b.primesLE := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨(smooth p pr ((Nat.dvd_of_mem_primeFactors hp).trans dd)).trans
      (le_max_left ..),pr⟩
  have div := prod_dvd_prod_of_subset D.primeFactors b.primesLE id sub
  simp only [id_eq,Nat.prod_primeFactors_of_squarefree sq] at div
  have dle : D≤Q := Nat.le_of_dvd qp div
  have heq : (2*(u:ℤ)+1)^2-(D:ℤ)*(2*(t:ℤ))^2=1 := by
    have := (show (t:ℤ)^2*D=u*((u:ℤ)+1) by exact_mod_cast eq)
    nlinarith only [this]
  let w : Solution₁ (D:ℤ) := Solution₁.mk (2*(u:ℤ)+1) (2*(t:ℤ)) heq
  have x : 1<w.x := by change 1<2*(u:ℤ)+1; omega
  have y : 0≤w.y := by change 0≤2*(t:ℤ); omega
  have abs_y : w.y.natAbs=2*t := by
    change (2*(t:ℤ)).natAbs=2*t
    rw [Int.natAbs_mul]; rfl
  have ys (p : ℕ) (prime : p.Prime) (pv : p∣w.y.natAbs) : p≤b := by
    rw [abs_y] at pv
    rcases prime.dvd_mul.mp pv with two|fac
    · exact (Nat.le_of_dvd (by decide) two).trans (le_max_right ..)
    · have dv : t∣u*(u+1) := by rw [←eq,pow_two]; exact (dvd_mul_right ..).trans (dvd_mul_right ..)
      exact (smooth p prime (fac.trans dv)).trans (le_max_left ..)
  have h := hcap D w x y ys
  have big : u≤w.x.natAbs := by
    change u≤(2*(u:ℤ)+1).natAbs
    omega
  exact (big.trans h).trans (le_sup (mem_range.mpr (by omega : D<Q+1)))

#print axioms bounded_neighbors_of_valuation
end
end CunninghamChain.SmoothNeighbors
