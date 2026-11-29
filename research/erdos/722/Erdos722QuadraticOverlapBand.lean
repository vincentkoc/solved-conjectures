import Erdos722UpperPackingQuarter
import Erdos722LowerPackingQuarter

/-! Simultaneous upper and support-sensitive lower bounds at full packing size. -/
namespace Erdos722.BlockRefinements
open Finset Real Equiv Erdos722.RefinementPacking
noncomputable section

theorem quadratic_two_sided_model (d k a : ℕ) (ha : 1≤a) (ak : a≤k) (fit : 16*2^k≤d)
    (M : Model (Fin ((4^d)^2+1)) 3 5 (4^d+1)) :
    ∃ F,M.Separated (tiltedOverlap d k a) F ∧ M.LowerSupported (lowerError (4^d) d a*M.fullMean) F ∧
      2^(16*a*d*(4^d)^2)≤F.card := by
  let q := 4^d
  let Q : ℝ := (2:ℝ)^(16*a*d*q^2)
  let N : ℝ := Fintype.card M.Word
  let P : ℝ := (q^2+1).factorial
  have pk : 0<2^k := pow_pos (by decide) _
  have d5 : 5≤d := by omega
  have posQ : 0<Q := by dsimp only [Q];positivity
  have posP : 0<P := by dsimp only [P];positivity
  have posN : 0<N := by dsimp only [N];exact_mod_cast Fintype.card_pos
  have theta := tiltedOverlap_le_one d5 (ha.trans ak) ak
  have low (w : M.Word) (g : Perm (Fin (q^2+1))) (W : Finset M.Word)
      (small : ∀ u∈W,((M.blocks u∩relabel g (M.blocks w)).card:ℝ)≤M.supportMean (relabel g (M.blocks w))-
            lowerError q d a*M.fullMean) : (W.card:ℝ)≤N/(4*Q*P) :=
    lower_quarter ha (by omega) M (relabel_design (M.ordinary w) g) W small
  obtain ⟨F,upper,lower,count⟩ := M.two_sided_family theta (upper_quarter ha ak fit M) low
  change N≤(F.card:ℝ)*(2*(N/(4*Q)+(Fintype.card (Fin (q^2+1))).factorial*(N/(4*Q*P)))) at count
  rw [Fintype.card_fin] at count
  change N≤(F.card:ℝ)*(2*(N/(4*Q)+P*(N/(4*Q*P)))) at count
  have value : 2*(N/(4*Q)+P*(N/(4*Q*P)))=N/Q := by field_simp;ring
  rw [value,←mul_div_assoc,le_div_iff₀ posQ] at count
  have many : Q≤F.card := le_of_mul_le_mul_right (by linarith only [count] : Q*N≤(F.card:ℝ)*N) posN
  refine ⟨F,upper,lower,?_⟩
  dsimp only [Q,q] at many
  exact_mod_cast many

#print axioms quadratic_two_sided_model
end
end Erdos722.BlockRefinements