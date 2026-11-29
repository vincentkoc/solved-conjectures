import Green51GuaranteedPopularity
import Green51CircuitLoadDiscrepancy
import Green51DyadicCircuitBudget

/-! # A failing half-density input forces an integer approximation -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularHyperplanes Green51PopularLayers Green51GirthFrame
open Green51UnevenAddresses Green51CircuitQuantization Green53ParityThreshold Module
open scoped Classical
namespace Green51CorrectionDistribution

theorem failing_circuit (n : ℕ) : ∃ (A C : Finset (Cube n)), 2^n≤2*A.card ∧
    ShortestOddCircuit (univ.filter (fun z => (representatives A z).card≤value n 1)) C := by
  classical
  have fail : ¬permits n 1 (value n 1+1) := fun h => by have e := greatest h; omega
  unfold permits at fail
  push_neg at fail
  obtain ⟨A,half,miss⟩ := fail
  let D := univ.filter (fun z : Cube n => (representatives A z).card≤value n 1)
  rcases choose_circuit D with ⟨ψ,ok⟩|⟨C,c⟩
  · have kernel_bound {j : ℕ} (l : Dual F (Cube j)) : j≤finrank F l.ker+1 := by
      have eq := l.finrank_range_add_finrank_ker
      have le := Submodule.finrank_le l.range
      rw [finrank_self] at le
      rw [finrank_fin_fun] at eq
      omega
    obtain ⟨z,hz,weak⟩ := miss _ (kernel_bound ψ)
    have zin : z∈D := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact (zero_ne_one ((LinearMap.mem_ker.mp hz).symm.trans (ok z zin))).elim
  · exact ⟨A,C,half,c⟩

theorem one_load {n B : ℕ} (hb : 0<B) (small : 2*B*value n 1≤2^n) :
    ∃ g t b : ℕ, t+g=n+1 ∧ B≤g ∧
      (B:ℝ)*|(g:ℝ)*b-2^t|≤5*(2:ℝ)^t*((g:ℝ)-B) := by
  classical
  obtain ⟨A,C,half,c⟩ := failing_circuit n
  let L := 2*value n 1
  have cap (x : Cube n) (hx : x∈C) : (errors A x 1).card≤L := by
    have q := (mem_filter.mp (c.1 hx)).2
    have h := same_count A x
    change _≤2*value n 1
    omega
  obtain ⟨h,t,rank,dims,C',size,f,form⟩ := circuit_loads A c cap
  let g : ℝ := C.card
  let Q : ℝ := 2^t
  let S : ℝ := 2^h
  have ng : 0<C.card := by obtain ⟨j,hj⟩ := c.2.1;omega
  have g0 : 0<g := by dsimp [g];exact_mod_cast ng
  have q0 : 0<Q := by dsimp [Q];positivity
  have s0 : 0<S := by dsimp [S];positivity
  have bp : (0:ℝ)<B := by exact_mod_cast hb
  have N : (2:ℝ)^n=Q*S := by dsimp [Q,S];rw [←pow_add,dims]
  have scale : (B:ℝ)*L≤Q*S := by
    rw [←N]
    have nat : B*L≤2^n := by change B*(2*value n 1)≤2^n; nlinarith only [small]
    exact_mod_cast nat
  change S*(∑ i:C',|g*(bucket f i).card-Q|)≤5*g*(g*L-(2:ℝ)^n) at form
  rw [N] at form
  have ne : C'.Nonempty := card_pos.mp (size ▸ ng)
  obtain ⟨y,hy⟩ := ne
  let err (i : C') := |g*(bucket f i).card-Q|
  obtain ⟨i,_,least⟩ := exists_min_image (univ : Finset C') err ⟨⟨y,hy⟩,mem_univ _⟩
  have lo := sum_le_sum (s:=univ) (fun j (hj : j∈univ) => least j hj)
  have total : (∑ _j:C',err i)=g*err i := by simp [size,g]
  rw [total] at lo
  have weighted := mul_le_mul_of_nonneg_left lo s0.le
  have z := load_budget g0 s0 q0 bp scale (abs_nonneg (g*(bucket f i).card-Q))
    (by change S*g*(err i)≤_;dsimp only [err] at weighted ⊢;linarith only [form,weighted])
  have r : (B:ℝ)≤(C.card:ℝ) := z.1
  exact ⟨C.card,t,(bucket f i).card,by omega,by exact_mod_cast r,z.2⟩

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.failing_circuit
#print axioms Green51CorrectionDistribution.one_load
