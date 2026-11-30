import CunninghamJonesSmallEvenConstants

/-! A quadratic lower degree window, uniform in the allowed number of constant-term bits. -/
namespace CunninghamChain.JonesDiscriminant
open Polynomial JonesDyadic
open scoped Polynomial

private theorem bits_sq {s : ℕ} (hs : 256≤ s) : (Nat.log 2 s+2)^2≤ s := by
  have more (n : ℕ) (hn : 8≤n) : (n+2)^2≤2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 2 n];nlinarith [Nat.mul_le_mul_left n hn]
  have h : 8≤Nat.log 2 s := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hs
  exact (more _ h).trans (Nat.pow_log_le_self 2 (by omega))

private theorem relative_budget {s e b : ℕ} (large : (64*b)^2≤ s) (hs : 256≤ s)
    (cap : (e+1)^2≤ s) :
    b*(8*s*(Nat.log 2 s+e+3)+9)≤ s^2 := by
  let K := max (Nat.log 2 s+2) (e+1)
  have kk : K^2≤ s := by
    rcases le_total (Nat.log 2 s+2) (e+1) with l|r
    · simpa [K,max_eq_right l] using cap
    · simpa [K,max_eq_left r] using bits_sq hs
  have mix : 64*b*K≤ s := by
    rcases le_total (64*b) K with l|r
    · exact (Nat.mul_le_mul_right K l).trans (by simpa [sq] using kk)
    · exact (Nat.mul_le_mul_left (64*b) r).trans (by simpa [sq] using large)
  have l₁ : Nat.log 2 s+2≤K := le_max_left ..
  have l₂ : e+1≤K := le_max_right ..
  have l : Nat.log 2 s+e+3≤2*K := by omega
  have bK : b≤b*K := by simpa using Nat.mul_le_mul_left b (show 1≤K by omega)
  have bsub : 8*b*(Nat.log 2 s+e+3)+9*b≤ s := by
    nlinarith only [Nat.mul_le_mul_left (8*b) l,bK,mix]
  have extra : 9*b≤9*b*s := by simpa using Nat.mul_le_mul_left (9*b) (show 1≤ s by omega)
  nlinarith only [Nat.mul_le_mul_right s bsub,extra]

/-- For sufficiently large t, a factor with constant of absolute value at most 2^e forces
a degree at least a fraction H/(H+1) of (t-2)(t+1)/e, unless j is the prescribed degree. -/
theorem off_diagonal_quadratic_gap {H t j e : ℕ} (ht : 3≤t) (ho : Odd t) (hne : j≠t)
    (scale : (64*(H+1)^2)^2≤t) (small : e^2+2*e+3≤t)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) (cap : (A.coeff 0).natAbs≤2^e) :
    t<j ∧ H*((t-2)*(t+1)) ≤ (H+1)*((j+1)*e) := by
  have hj : t<j := by
    by_contra no
    have := parameter_le_constant_bits_sq ht ho (by omega : j<t) hA cap
    omega
  refine ⟨hj,?_⟩
  let a := (t-2)*(t+1)
  let c := (j+1)*e
  let g := a-c
  have hH : 1≤(H+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hs : 256≤t+1 := by
    have p := Nat.pow_le_pow_left (Nat.mul_le_mul_left 64 hH) 2
    norm_num at p
    omega
  have rb := relative_budget (Nat.le_succ_of_le scale) hs (by nlinarith only [small] : (e+1)^2≤t+1)
  have sqg := quadratic_degree_window ht ho hj hA cap
  have square : ((H+1)*g)^2≤a^2 := by
    calc
      _ = (H+1)^2*g^2 := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_left _ sqg
      _ = (t-2)^2*((H+1)^2*(8*(t+1)*(Nat.log 2 (t+1)+e+3)+9)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ rb
      _ = _ := (mul_pow ..).symm
  have final : (H+1)*g≤a := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp square
  change H*a≤(H+1)*c
  by_cases h : c≤a
  · have de : g+c=a := Nat.sub_add_cancel h
    have m := congrArg (fun z : ℕ => (H+1)*z) de
    nlinarith only [m,final]
  · exact (Nat.mul_le_mul_right a (Nat.le_succ H)).trans (Nat.mul_le_mul_left _ (by omega))

#print axioms off_diagonal_quadratic_gap
end CunninghamChain.JonesDiscriminant
