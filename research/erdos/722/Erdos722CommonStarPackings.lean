import Erdos722MixedShearPencils
import Erdos722ArtinSchreierChartCounts

/-! One family of labelled designs for a common affine star. Distinct
indices have exactly the entire infinity pencil in common. -/
namespace Erdos722.InversivePacking
open Finset OvoidSections
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

def chartNorm (θ : K →+* K) : Parameter K → K → K → K
  | .inl (s,a) => pulled classicalNorm s (representative a)
  | .inr (s,u) => pulled (titsNorm θ) s u

theorem each_design (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) (i : Parameter K) :
    (design (chartNorm θ i)).IsBlockDesign 3 (Fintype.card K+1) := by
  rcases i with ⟨s,a⟩|⟨s,u⟩
  · exact chart_design _ _ _ (companion_design θ sq)
  · exact chart_design _ _ _ (suzuki_design θ sq)

theorem same_index_of_ordinary (m : ℕ) (hm : 0 < m) (ord : Fintype.card K=2^(2*m+1))
    {i j : Parameter K} {B : Finset (Label K)} (bf : none∉B)
    (first : circle (chartNorm (iterateFrobenius K 2 (m+1)) i) B)
    (second : circle (chartNorm (iterateFrobenius K 2 (m+1)) j) B) : i=j := by
  let k := m+1
  have degree : 2<2^k := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [k];omega : 2≤k)
    omega
  have eq := first.1
  rw [ord] at eq
  have h : 2*2^k≤2^(2*m+1) := by
    rw [mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [k];omega)
  have large : 2*2^k<B.card := by omega
  rcases i with ⟨s,a⟩|⟨s,u⟩ <;> rcases j with ⟨t,b⟩|⟨t,v⟩
  · obtain ⟨rfl,co⟩ := classical_rigid bf (by omega) first second
    have ab : a=b := Subtype.ext (by simpa only [representative_spec] using co)
    rw [ab]
  · exact (mixed_impossible k degree bf large first second).elim
  · exact (mixed_impossible k degree bf large second first).elim
  · obtain ⟨rfl,rfl⟩ := twisted_rigid k degree (tits_field_power m ord) bf large first second
    rfl

theorem common_iff (m : ℕ) (hm : 0 < m) (ord : Fintype.card K=2^(2*m+1)) {i j : Parameter K} (diff : i≠j)
    (B : Finset (Label K)) :
    let θ := iterateFrobenius K 2 (m+1)
    B∈design (chartNorm θ i) ∧ B∈design (chartNorm θ j) ↔ B∈design (chartNorm θ i) ∧ none∈B := by
  classical
  simp only [design,mem_filter,mem_univ,true_and]
  refine and_congr_right (fun first ↦ ⟨?_,fun inf ↦ (identical_at_infinity _ _ inf).mp first⟩)
  intro second
  by_contra bf
  exact diff (same_index_of_ordinary m hm ord bf first second)

#print axioms chartNorm
#print axioms each_design
#print axioms same_index_of_ordinary
#print axioms common_iff
end
end Erdos722.InversivePacking
