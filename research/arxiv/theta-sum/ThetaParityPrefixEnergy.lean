import ThetaParityNumeratorEnergy
import ThetaPrefixSquareBudget

/-! Complete-numerator mean square bounds the energy of all prefixes of an actual denominator block. -/
namespace Arxiv.«2501.03234».ThetaParityPrefixEnergy
open Finset Real ThetaShortReciprocalBlocks ThetaCotangentTriangle ThetaParityNumeratorEnergy
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def arg (p j : ℕ) : ZMod p := ((2*j+1:ℕ):ZMod p)

theorem arg_ne {j : ℕ} (hj : j<p/2) : arg p j≠0 := by
  intro h
  have hh := congrArg ZMod.val h
  rw [arg,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hh
  omega

omit [Fact p.Prime] in
theorem arg_inj {j k : ℕ} (hj : j<p/2) (hk : k<p/2) (h : arg p j=arg p k) : j=k := by
  have hh := congrArg ZMod.val h
  simp only [arg,ZMod.val_natCast_of_lt (show 2*j+1<p by omega),ZMod.val_natCast_of_lt (show 2*k+1<p by omega)] at hh
  omega

theorem quotient (hp : p%2=1) {j k : ℕ} (hj : j<p/2) (hk : k<p/2) :
    sgn p j k=parity ((arg p j)⁻¹*arg p k) := by
  let x := (arg p j)⁻¹*arg p k
  have h₀ : x≠0 := mul_ne_zero (inv_ne_zero (arg_ne hj)) (arg_ne hk)
  have hx := x.val_lt
  have he : ((2*k+1:ℕ):ZMod p)/((2*j+1:ℕ):ZMod p)=x := by simp only [x,arg,div_eq_mul_inv,mul_comm]
  change ((quotientSign p (2*j+1) (2*k+1):ℤ):ℝ)=parity x
  unfold quotientSign
  rw [he]
  simp only [parity,ThetaFourier.odds,mem_filter,mem_univ,true_and,ZMod.neg_val,if_neg h₀]
  by_cases h : x.val%2=1
  · simp [h,show (p-x.val)%2≠1 by omega]
  · simp [h,show (p-x.val)%2=1 by omega]

theorem fixed_length (hp : p%2=1) {J n K : ℕ} (hfit : J+n≤p/2) (hK : K≤p/2) :
    ∑ k∈range K,(∑ j∈range n,sgn p (J+j) k)^2 ≤ 4*(p:ℝ)*n*(harmonic (p/2):ℝ)^2 := by
  classical
  let f := fun j => (arg p (J+j))⁻¹
  let D := (range n).image f
  have hI : Set.InjOn f (range n) := by
    intro j hj k hk he
    have h := arg_inj (p:=p) (j:=J+j) (k:=J+k) (by have := mem_range.mp hj;omega)
      (by have := mem_range.mp hk;omega) (inv_inj.mp he)
    omega
  have hO : Set.InjOn (arg p) (range K) := fun j hj k hk h =>
    arg_inj ((mem_range.mp hj).trans_le hK) ((mem_range.mp hk).trans_le hK) h
  have hcard : D.card=n := (card_image_of_injOn hI).trans (card_range _)
  have hrow (k : ℕ) (hk : k∈range K) : (∑ j∈range n,sgn p (J+j) k)=∑ d∈D,parity (d*arg p k) := by
    rw [show D=(range n).image f from rfl,sum_image hI]
    apply sum_congr rfl
    intro j hj
    exact quotient hp (by have := mem_range.mp hj;omega) ((mem_range.mp hk).trans_le hK)
  have he := sum_le_sum_of_subset_of_nonneg (subset_univ ((range K).image (arg p))) (fun x _ _ => sq_nonneg (∑ d∈D,parity (d*x)))
  rw [sum_image hO] at he
  rw [sum_congr rfl (fun k hk => congrArg (·^2) (hrow k hk))]
  apply he.trans
  simpa only [hcard] using mean_square hp D

theorem all_prefixes (hp : p%2=1) {J N : ℕ} (hN : N≤p/2) (hJ : J≤N) :
    ∑ k∈range N,ThetaPrefixSquareBudget.energy (fun j => sgn p (J+j) k) (N-J) ≤
      4*(p:ℝ)*(N:ℝ)^2*(harmonic (p/2):ℝ)^2 := by
  simp only [ThetaPrefixSquareBudget.energy,ThetaPrefixSquareBudget.partialSum]
  rw [sum_comm]
  have h (m : ℕ) (hm : m∈range (N-J)) :=
    fixed_length hp (J:=J) (n:=m+1) (by have := mem_range.mp hm;omega) hN
  apply (sum_le_sum h).trans
  calc _ ≤ ∑ _m∈range (N-J),4*(p:ℝ)*N*(harmonic (p/2):ℝ)^2 := by
         apply sum_le_sum;intro m hm
         gcongr
         exact_mod_cast (show m+1≤N by have := mem_range.mp hm;omega)
       _ ≤ _ := by
         simp only [sum_const,card_range,nsmul_eq_mul]
         have hm : ((N-J:ℕ):ℝ)≤N := by exact_mod_cast Nat.sub_le N J
         nlinarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0≤4*(p:ℝ)*N*(harmonic (p/2):ℝ)^2)]

#print axioms fixed_length
#print axioms all_prefixes
end
end Arxiv.«2501.03234».ThetaParityPrefixEnergy
