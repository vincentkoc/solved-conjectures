import Green51TernaryDimensionExclusion
import Green51CircuitLoadDiscrepancy
import Green51SharpLogPopularity

/-! # A stronger logarithmic popular-hyperplane guarantee in three times power-of-two dimensions -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularHyperplanes Green51PopularLayers Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51CircuitQuantization

theorem triple_power_hyperplane {d : ℕ} (hd : 16≤d) (A : Finset (Cube (3*2^d)))
    (half : 2^(3*2^d)≤2*A.card) :
    ∃ H : Submodule F (Cube (3*2^d)), 3*2^d≤finrank F H+1 ∧
      ∀ z∈H, 2^(3*2^d)<2*denominator d*(representatives A z).card := by
  let n := 3*2^d
  let B := denominator d
  let m := 2^n/(2*B)
  let L := 2*m
  let D := univ.filter (fun z : Cube n => (representatives A z).card≤ m)
  obtain ⟨_,positive,_,_⟩ := denominator_bounds hd
  have pb : 0 < B := by
    have h : 0<2^d := by positivity
    change 0 < denominator d
    omega
  have small : B*L≤2^n := by
    have z := Nat.mul_div_le (2^n) (2*B)
    change B*(2*(2^n/(2*B)))≤2^n
    nlinarith only [z]
  rcases choose_circuit D with ⟨ψ,ok⟩|⟨C,c⟩
  · refine ⟨ψ.ker,?_,?_⟩
    · have kernel_bound {j : ℕ} (l : Dual F (Cube j)) : j≤finrank F l.ker+1 := by
        have eq := l.finrank_range_add_finrank_ker
        have le := Submodule.finrank_le l.range
        rw [finrank_self] at le
        rw [finrank_fin_fun] at eq
        omega
      exact kernel_bound ψ
    · intro z hz
      have out : z∉D := by
        intro ins
        exact zero_ne_one ((LinearMap.mem_ker.mp hz).symm.trans (ok z ins))
      have sharp : m<(representatives A z).card := by simpa [D] using out
      have w := (Nat.div_lt_iff_lt_mul (show 0<2*B by omega)).mp sharp
      simpa [n,B,mul_comm] using w
  · exfalso
    have cap (x : Cube n) (hx : x∈C) : (errors A x 1).card≤L := by
      have q := (mem_filter.mp (c.1 hx)).2
      have h := same_count A x
      change _≤2*m
      omega
    obtain ⟨h,t,rank,dims,C',size,f,form⟩ := circuit_loads A c cap
    let g : ℝ := C.card
    let Q : ℝ := 2^t
    let S : ℝ := 2^h
    have g0 : 0<g := by obtain ⟨j,hj⟩ := c.2.1;dsimp [g];exact_mod_cast (show 0<C.card by omega)
    have q0 : 0<Q := by dsimp [Q];positivity
    have s0 : 0<S := by dsimp [S];positivity
    have bp : (0:ℝ)<B := by exact_mod_cast pb
    have N : (2:ℝ)^n=Q*S := by dsimp [Q,S]; rw [←pow_add,dims]
    have scale : (B:ℝ)*L≤Q*S := by rw [←N];exact_mod_cast small
    change S*(∑ i:C',|g*(bucket f i).card-Q|)≤5*g*(g*L-(2:ℝ)^n) at form
    rw [N] at form
    have assumption (δ : ℝ) (nonneg : 0≤δ) (gap : ∀ b : ℕ, δ≤|g*b-Q|) :
        (B:ℝ)≤g ∧ (B:ℝ)*δ≤5*Q*(g-B) := by
      have lower := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => gap (bucket f i).card)
      have keq : (∑ _i:C', δ)=g*δ := by simp [g,size]
      rw [keq] at lower
      have bound := mul_le_mul_of_nonneg_left lower s0.le
      exact load_budget g0 s0 q0 bp scale nonneg (by linarith only [form,bound])
    have rk := (assumption 0 le_rfl (fun _ => abs_nonneg _)).1
    have real : (h+1:ℕ)=C.card := rank
    dsimp only [g,B] at rk
    apply no_phase hd dims (by rw [real]; exact_mod_cast rk)
    intro δ nonneg gap
    rw [real] at gap ⊢
    exact (assumption δ nonneg gap).2

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.triple_power_hyperplane
