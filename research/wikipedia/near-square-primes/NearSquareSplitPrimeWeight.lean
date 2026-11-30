import NearSquarePrimitiveDivisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! The weighted split-prime bound follows from the modulus-four progression PNT by finite summation. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset Real Filter
open scoped Topology ArithmeticFunction.vonMangoldt

noncomputable def splitTerm (n : ℕ) : ℝ := if n%4=1 then Λ n else 0
def SplitPNT : Prop :=
  Tendsto (fun N : ℕ => (∑ n ∈ range N,splitTerm n)/(N:ℝ)) atTop (𝓝 (1/2))

noncomputable def splitWeight (X : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE X).filter (fun p => p%4=1), log p/((p:ℝ)-1)

private theorem partial_harmonic (f : ℕ → ℝ) (a C : ℝ) (ha : 0 ≤ a)
    (bound : ∀ N : ℕ, ∑ i ∈ range N, f i ≤ a*N+C) (N : ℕ) :
    ∑ i ∈ range N, f i/((i:ℝ)+1) ≤ a*(1+log N)+C := by
  let slack := fun n : ℕ => a*n+C-∑ i ∈ range n, f i
  have pos (n : ℕ) : 0 ≤ slack n := sub_nonneg.mpr (bound n)
  have aux (n : ℕ) :
      (∑ i ∈ range n, f i/((i:ℝ)+1))+slack n/((n:ℝ)+1) ≤
      a*(harmonic n:ℝ)+C := by
    induction n with
    | zero => simp [slack,harmonic]
    | succ n ih =>
      have update : slack (n+1) = slack n+a-f n := by simp [slack,sum_range_succ]; ring
      have dec : slack (n+1)/((n:ℝ)+1+1) ≤ slack (n+1)/((n:ℝ)+1) :=
        div_le_div_of_nonneg_left (pos _) (by positivity) (by linarith)
      rw [sum_range_succ,Nat.cast_succ,harmonic_succ]
      push_cast
      calc
        _ ≤ ((∑ i ∈ range n, f i/((i:ℝ)+1))+slack n/((n:ℝ)+1)) + a/((n:ℝ)+1) := by
          rw [update] at dec ⊢
          linarith only [dec,show (slack n+a-f n)/((n:ℝ)+1)=slack n/((n:ℝ)+1)+a/((n:ℝ)+1)-f n/((n:ℝ)+1) by ring]
        _ ≤ _ := by linarith only [ih,show a*((harmonic n:ℝ)+((n:ℝ)+1)⁻¹)=a*(harmonic n:ℝ)+a/((n:ℝ)+1) by ring]
  have fin := aux N
  have nonneg : 0 ≤ slack N/((N:ℝ)+1) := div_nonneg (pos N) (by positivity)
  have hb := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) ha
  linarith

theorem split_weight_bound (pnt : SplitPNT) {a : ℝ} (ha : 1/2<a) :
    ∃ C : ℝ, ∀ X : ℕ, splitWeight X ≤ a*log X+C := by
  have ev := (tendsto_order.mp pnt).2 a ha
  obtain ⟨K,hK⟩ := eventually_atTop.mp ev
  let f := fun i : ℕ => splitTerm (i+2)
  let C := ∑ i ∈ range (K+2), splitTerm i
  have nonneg (i : ℕ) : 0 ≤ splitTerm i := by unfold splitTerm; split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]
  have cutoff (N : ℕ) : ∑ i ∈ range N, f i ≤ a*N+(C+2*a) := by
    have le : ∑ i ∈ range N, f i ≤ ∑ i ∈ range (N+2), splitTerm i := by
      rw [add_comm N 2, sum_range_add]
      simp only [f,add_comm 2] at *
      linarith [show 0 ≤ ∑ i ∈ range 2, splitTerm i from sum_nonneg fun i _ => nonneg i]
    by_cases h : K ≤ N+2
    · have pos : 0<(N+2:ℕ) := by omega
      have small := (div_lt_iff₀ (Nat.cast_pos.mpr pos : (0:ℝ)<(N+2:ℕ))).mp (hK (N+2) h)
      push_cast at small
      have cpos : 0 ≤ C := sum_nonneg fun i _ => nonneg i
      linarith
    · have l : ∑ i ∈ range (N+2),splitTerm i ≤ C := sum_le_sum_of_subset_of_nonneg
          (range_mono (by omega)) (fun i _ _ => nonneg i)
      have ap : 0 ≤ a := by linarith
      nlinarith [show 0 ≤ (N:ℝ) by positivity]
  refine ⟨a+C+2*a,fun X => ?_⟩
  have weighted := partial_harmonic f a (C+2*a) (by linarith) cutoff X
  have ub : splitWeight X ≤ ∑ i ∈ range X, f i/((i:ℝ)+1) := by
    let P := (Nat.primesLE X).filter (fun p => p%4=1)
    let h := fun p : ℕ => p-2
    let w := fun i : ℕ => f i/((i:ℝ)+1)
    have data (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p%4=1 ∧ h p+2=p ∧ h p<X := by
      obtain ⟨inX,mod4⟩ := mem_filter.mp hp
      obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp inX
      have := prime.two_le
      exact ⟨prime,mod4,by dsimp [h];omega,by dsimp [h];omega⟩
    have inj : Set.InjOn h P := by
      intro i hi j hj e
      exact (data i hi).2.2.1.symm.trans ((congrArg (fun t : ℕ => t+2) e).trans (data j hj).2.2.1)
    calc
      _ = ∑ p ∈ P, w (h p) := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨prime,mod4,e,_⟩ := data p hp
        have den : (p:ℝ)-1=(h p:ℝ)+1 := by
          have e' : (h p:ℝ)+2=p := by exact_mod_cast e
          linarith
        simp [w,f,splitTerm,e,mod4,ArithmeticFunction.vonMangoldt_apply_prime prime,den]
      _ = ∑ i ∈ P.image h, w i := (sum_image (f:=w) inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
        intro i hi; obtain ⟨p,hp,rfl⟩ := mem_image.mp hi; exact mem_range.mpr (data p hp).2.2.2)
        (fun i _ _ => div_nonneg (nonneg _) (by positivity))
  linarith

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.split_weight_bound

end PrimesAndPerfectSquares.PrimitiveFactors
