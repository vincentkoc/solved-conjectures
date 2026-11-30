import Erdos478PencilMinorCertificate
import Erdos478PolynomialRelationHeight

/-! Norm bit length is linear in the row coefficient bound, uniformly for a fixed tuple. -/
namespace Erdos478.QuadraticPencils
open Finset NumberField MultiplicativeErasures PolynomialErasures
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem moment_house_bits {s : ℕ} (j : ℕ) (x : Fin s → K) :
    ∃ c : ℕ,∀ B (a : Fin s → ℤ),(∀ i,(a i).natAbs≤B) → house (moment j a x)≤(2:ℝ)^(c*(B+1)) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (∑ i,house ((x i)^j))
  have cap (i) : house ((x i)^j)≤(2:ℝ)^m :=
    ((single_le_sum (f:=fun l => house ((x l)^j)) (fun l _ => house_nonneg _) (mem_univ i)).trans hm).trans
      (by exact_mod_cast m.lt_two_pow_self.le)
  refine ⟨(s+2)*(m+1),fun B a ha => ?_⟩
  have v := relation_house_bits (fun i => (x i)^j) cap a ha false
  simpa only [relationValue,Bool.false_eq_true,if_false,moment,Nat.mul_right_comm (s+2) (B+1)] using v

theorem norm_minor_bits {s t : ℕ} (z : Fin (s+t) → 𝓞 K) :
    ∃ c : ℕ,∀ B (a : Fin s → ℤ) (b : Fin t → ℤ),(∀ i,(a i).natAbs≤B) →
      (∀ i,(b i).natAbs≤B) → (Algebra.norm ℤ (tupleMinor a b z)).natAbs ≤ 2^(c*(B+1)) := by
  let x := fun i : Fin s => (z (i.castAdd t):K)
  let y := fun j : Fin t => (z (j.natAdd s):K)
  obtain ⟨c₁,l₁⟩ := moment_house_bits 1 x
  obtain ⟨c₂,l₂⟩ := moment_house_bits 2 x
  obtain ⟨d₁,r₁⟩ := moment_house_bits 1 y
  obtain ⟨d₂,r₂⟩ := moment_house_bits 2 y
  let M := c₁+c₂+d₁+d₂
  let D := Module.finrank ℚ K
  refine ⟨(M+1)*D,?_⟩
  intro B a b ha hb
  have prod (u v : K) (c d : ℕ) (small : c+d≤M)
      (hu : house u≤(2:ℝ)^(c*(B+1))) (hv : house v≤(2:ℝ)^(d*(B+1))) :
      house (u*v)≤(2:ℝ)^(M*(B+1)) := by
    calc
      _≤house u*house v := by simpa only [house,map_mul] using norm_mul_le (canonicalEmbedding K u) (canonicalEmbedding K v)
      _≤2^(c*(B+1))*2^(d*(B+1)) := mul_le_mul hu hv (house_nonneg _) (by positivity)
      _≤_ := by rw [←pow_add,←Nat.add_mul];exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ small)
  have one := prod _ _ _ _ (show c₂+d₁≤M by unfold M;omega) (l₂ B a ha) (r₁ B b hb)
  have two := prod _ _ _ _ (show c₁+d₂≤M by unfold M;omega) (l₁ B a ha) (r₂ B b hb)
  have mapped : house ((tupleMinor a b z : 𝓞 K):K)≤(2:ℝ)^((M+1)*(B+1)) := by
    change house (algebraMap (𝓞 K) K (tupleMinor a b z))≤_
    rw [map_tupleMinor]
    change house (moment 2 a x * moment 1 b y - moment 1 a x * moment 2 b y)≤_
    calc
      _≤_ := (show house (_-_)≤house _+house _ from norm_sub_le_of_map _ _)
      _≤2^(M*(B+1))+2^(M*(B+1)) := add_le_add one two
      _=2^(M*(B+1)+1) := by rw [pow_succ];ring
      _≤_ := pow_le_pow_right₀ (by norm_num) (by rw [Nat.add_mul M 1, Nat.one_mul];omega)
  have bound := (norm_natAbs_le_house (z:=tupleMinor a b z)).trans (pow_le_pow_left₀ (house_nonneg _) mapped D)
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  rwa [←pow_mul,Nat.mul_right_comm (M+1) (B+1)] at bound
where
  norm_sub_le_of_map (u v : K) : house (u-v)≤house u+house v := by
    simp only [house,map_sub]
    exact norm_sub_le _ _

#print axioms moment_house_bits
#print axioms norm_minor_bits
end
end Erdos478.QuadraticPencils
