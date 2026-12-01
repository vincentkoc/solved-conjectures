import Erdos722SuzukiShearRigidity

/-! A full quadratic circle yields a vertical shift affine in x. On a
Suzuki–Tits section its Frobenius is a product of two affine polynomials. -/
namespace Erdos722.InversivePacking
open Finset Polynomial OvoidSections
open scoped Polynomial Classical
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem mixed_impossible (k : ℕ) (degree : 2 < 2^k) {s t : Kˣ} {u v : K}
    {B : Finset (Label K)} (bf : none∉B) (large : 2*2^k<B.card)
    (first : circle (pulled classicalNorm s u) B)
    (second : circle (pulled (titsNorm (iterateFrobenius K 2 k)) t v) B) : False := by
  let φ := frobenius K 2
  let θ := iterateFrobenius K 2 k
  obtain ⟨a,b,c,old⟩ := normalized_classical s u first bf
  obtain ⟨d,e,f,new⟩ := normalized_twisted θ t v second bf
  have cnt := count_columns bf _ _ (fun x y hit ↦ (old x y).mp hit)
  have enough : 2^k<(columns B).card := by omega
  let A : K[X] := C ((t:K)/θ (t:K))*X+C e
  let L : K[X] := C (s:K)⁻¹*X+C b
  let P : K[X] := C (θ b)-A*L
  have low : P.natDegree≤2 := (natDegree_sub_le _ _).trans (max_le (by simp)
    (natDegree_mul_le.trans (Nat.add_le_add (affine_poly_degree _ _) (affine_poly_degree _ _))))
  have vanish (x : K) (hx : x∈columns B) : θ (s:K)⁻¹*x^(2^k)+P.eval x=0 := by
    obtain ⟨y,hy⟩ := (mem_columns x).mp hx
    let l := (s:K)⁻¹*x+b
    have shift := shifts_agree φ θ ((old x y).mp hy) (fun z ↦ (old x z).symm.trans (new x z)) l
    have th := shift.mp (pow_two l)
    dsimp only [l] at th
    rw [map_add,map_mul] at th
    simp only [P,A,L,eval_sub,eval_mul,eval_add,eval_X,eval_C]
    change θ (s:K)⁻¹*θ x+_=0
    linear_combination th
  exact ((map_ne_zero θ).mpr (inv_ne_zero s.ne_zero)) (leading_vanish enough _ P (low.trans_lt degree) vanish)

#print axioms mixed_impossible
end Erdos722.InversivePacking
