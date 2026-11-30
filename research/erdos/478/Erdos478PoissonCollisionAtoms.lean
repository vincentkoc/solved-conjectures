import Erdos478CosetFixedFactorialMoments
import Erdos478ConditionalFixedHits
import Green51PointProbabilitySieve
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! Uniform factorial-error bounds for fixed-point atoms of alternating
cosets, obtained by inverting their checked binomial moments. -/
namespace Erdos478.PoissonGaps
open Finset Equiv Filter FrobeniusCounts Green51PoissonRows
open scoped Classical Topology
noncomputable section

def poissonCut (b s : ℕ) : ℝ := (∑ j∈range (s+1),(-1:ℝ)^j/(j.factorial:ℝ))/b.factorial

theorem sieve_coefficient (b j : ℕ) :
    sieveTerm b j/(b+j).factorial=((-1:ℝ)^j/j.factorial)/b.factorial := by
  have f := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b j)
  rw [Nat.add_sub_cancel_left] at f
  have eq : ((b+j).choose b:ℝ)*b.factorial*j.factorial=(b+j).factorial := by exact_mod_cast f
  dsimp [sieveTerm]
  field_simp
  rw [←eq]
  ring

theorem poissonCut_limit (b : ℕ) : Tendsto (poissonCut b) atTop (𝓝 (Real.exp (-1)/b.factorial)) := by
  have lim := (NormedSpace.expSeries_div_hasSum_exp (-1:ℝ)).tendsto_sum_nat
  rw [←Real.exp_eq_exp_ℝ] at lim
  exact (lim.comp (tendsto_add_atTop_nat 1)).div_const _

theorem cut_bracket {I : Type*} [Fintype I] (Z : I → ℕ) (b s : ℕ)
    (mom : ∀ j≤b+2*s+1,uniform I (fun i => ((Z i).choose j:ℝ))=1/j.factorial) :
    poissonCut b (2*s+1)≤uniform I (fun i => if Z i=b then (1:ℝ) else 0) ∧
      uniform I (fun i => if Z i=b then (1:ℝ) else 0)≤poissonCut b (2*s) := by
  have line (t : ℕ) (fit : t≤2*s+1) : uniform I (fun i => ∑ j∈range (t+1),
      sieveTerm b j*((Z i).choose (b+j):ℝ))=poissonCut b t := by
    unfold poissonCut
    rw [sum_div]
    let F (j : ℕ) (i : I) : ℝ := (Z i).choose (b+j)
    have dot : (fun i => ∑ j∈range (t+1),sieveTerm b j*((Z i).choose (b+j):ℝ)) =
        ∑ j∈range (t+1),sieveTerm b j • F j := by ext i;simp [F,Finset.sum_apply]
    rw [dot,map_sum]
    apply sum_congr rfl
    intro j hj
    rw [map_smul,smul_eq_mul]
    rw [show uniform I (F j)=1/(b+j).factorial from mom _ (by have := mem_range.mp hj;omega)]
    simpa only [mul_one_div] using sieve_coefficient b j
  have lo := uniform_mono (G:=I) (fun i => (row_bracket (Z i) b s).1)
  have hi := uniform_mono (G:=I) (fun i => (row_bracket (Z i) b s).2)
  exact ⟨(line (2*s+1) le_rfl).symm.le.trans lo,hi.trans (line (2*s) (by omega)).le⟩

theorem poissonCut_succ (b i : ℕ) : poissonCut b (i+1)=
    poissonCut b i+((-1:ℝ)^(i+1)/(i+1).factorial)/b.factorial := by
  simp only [poissonCut,sum_range_succ (n:=i+1),add_div]

theorem odd_cut (b s : ℕ) : poissonCut b (2*s+1)=poissonCut b (2*s)-
    1/((b.factorial:ℝ)*(2*s+1).factorial) := by
  rw [poissonCut_succ,pow_succ,pow_mul]
  norm_num
  ring

theorem even_cut (b s : ℕ) : poissonCut b (2*(s+1))=poissonCut b (2*s+1)+
    1/((b.factorial:ℝ)*(2*s+1+1).factorial) := by
  rw [show 2*(s+1)=2*s+1+1 by omega,poissonCut_succ,pow_succ,pow_succ,pow_mul]
  norm_num
  ring

theorem poissonCut_step (b s : ℕ) :
    poissonCut b (2*(s+1))≤poissonCut b (2*s) ∧
      poissonCut b (2*s+1)≤poissonCut b (2*(s+1)+1) := by
  have one (m : ℕ) : (1:ℝ)/(b.factorial*(m+1).factorial:ℝ)≤1/(b.factorial*m.factorial:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    omega
  constructor
  · rw [even_cut,odd_cut]
    linarith [one (2*s+1)]
  · rw [odd_cut b (s+1),even_cut,show 2*(s+1)+1=2*s+1+1+1 by omega]
    linarith [one (2*s+1+1)]

theorem poisson_between_cuts (b s : ℕ) :
    poissonCut b (2*s+1)≤Real.exp (-1)/b.factorial ∧
    Real.exp (-1)/b.factorial≤poissonCut b (2*s) := by
  have even : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.mpr (fun m => eventually_atTop.mpr ⟨m,fun n h => by omega⟩)
  have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := (tendsto_add_atTop_nat 1).comp even
  have dn : Antitone (fun n : ℕ => poissonCut b (2*n)) := antitone_nat_of_succ_le (fun j => (poissonCut_step b j).1)
  have up : Monotone (fun n : ℕ => poissonCut b (2*n+1)) := monotone_nat_of_le_succ (fun j => (poissonCut_step b j).2)
  exact ⟨ge_of_tendsto ((poissonCut_limit b).comp odd) (eventually_atTop.mpr ⟨s,fun _ hs => up hs⟩),
    le_of_tendsto ((poissonCut_limit b).comp even) (eventually_atTop.mpr ⟨s,fun _ hs => dn hs⟩)⟩

theorem coset_atom_error {G Y : Type*} [Group G] [Fintype Y] [DecidableEq Y] [MulAction G Y]
    (N : Subgroup G) [Fintype N] (alt : alternatingGroup Y≤N.map (MulAction.toPermHom G Y))
    (g : G) (b s : ℕ) (fit : b+2*s+3≤Fintype.card Y) :
    |uniform N (fun n => if fixedCount Y (n.val*g)=b then (1:ℝ) else 0)-Real.exp (-1)/b.factorial|≤
      1/((b.factorial:ℝ)*(2*s+1).factorial) := by
  have bounds := cut_bracket (fun n : N => fixedCount Y (n.val*g)) b s
    (fun j hj => alternating_coset_choose N j (by omega) alt g)
  have p := poisson_between_cuts b s
  have diff := odd_cut b s
  exact abs_le.mpr ⟨by linarith [bounds.1,p.2],by linarith [bounds.2,p.1]⟩

#print axioms coset_atom_error
#print axioms sieve_coefficient
#print axioms cut_bracket
#print axioms odd_cut
#print axioms poissonCut_step
end
end Erdos478.PoissonGaps
