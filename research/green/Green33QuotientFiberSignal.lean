import Green33CenteredCharacter
import Green33CoreSpectralSigns
import Green33QuotientMask

/-! One integer fiber imbalance tracks a nonzero Fourier amplitude to
inverse square-root accuracy. -/
namespace Green33CoreSpectrum
open Finset Green33ReflectionRigidity
open scoped Pointwise Classical
variable {G K:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

def pop (C:Finset G) (π:G→+K) (w a:K) : ℕ :=
  (C.filter fun b=>π b-w=a).card

omit [Fintype G] [DecidableEq G] in
theorem centered_inversion (C:Finset G) (π:G→+K) (w a:K) :
    ∑ j:Freq K,j.val (-a)*coeff C π w j.val=
      (Fintype.card K:ℂ)*pop C π w a-C.card := by
  let val (χ:AddChar K ℂ):=χ (-a)*coeff C π w χ
  have all:(∑ χ:AddChar K ℂ,val χ)=(Fintype.card K:ℂ)*pop C π w a := by
    dsimp only [val,coeff]
    simp only [mul_sum,←AddChar.map_add_eq_mul]
    rw [sum_comm]
    simp only [AddChar.sum_apply_eq_ite]
    have eq (z:G): -a+(π z-w)=0 ↔ π z-w=a := by rw [add_comm,←sub_eq_add_neg,sub_eq_zero]
    simp_rw [eq]
    rw [←sum_filter]
    simp [pop,mul_comm]
  have part:=sum_erase_add univ val (mem_univ (0:AddChar K ℂ))
  rw [all,sum_subtype (p:=fun χ:AddChar K ℂ=>χ≠0) (univ.erase 0) (by simp) val] at part
  have zero:val 0=C.card := by simp [val,coeff]
  rw [zero] at part
  exact eq_sub_of_add_eq part

omit [Fintype K] [DecidableEq K] in
private theorem twice_nonzero (half:∀ z:K,∃ u,u+u=z) (j:Freq K) : j.val+j.val≠0 := by
  intro eq
  apply j.property
  ext z
  obtain ⟨u,rfl⟩:=half z
  have ev:=DFunLike.congr_fun eq u
  simpa only [AddChar.map_add_eq_mul,AddChar.add_apply,AddChar.zero_apply,one_mul] using ev

/-- The doubled character remains nontrivial in an odd-order quotient. -/
def twice (half:∀ z:K,∃ u,u+u=z) (j:Freq K):Freq K :=
  ⟨j.val+j.val,twice_nonzero half j⟩


/-- A bound on the signed representation error controls one integral Fourier imbalance. -/
theorem integer_signal_bounded (C:Finset G) (c:G) (stable:reflectedPart C c=C)
    (B:ℝ) (nn:0≤B)
    (bound:(C.card:ℝ)^2-2*Fintype.card G+4*(univ\(C+C)).card+4≤B)
    (π:G→+K) (onto:Function.Surjective π) (half:∀ z:K,∃ u,u+u=z)
    (non:1<Fintype.card K) (s:ℝ) (big:B+2≤s) (root:s^2=C.card) :
    ∃ (σ:Freq K→ℝ) (a:K) (z:ℤ), (∀ j,σ j=1 ∨ σ j= -1) ∧
      1≤‖mask σ a‖ ∧
      ‖(z:ℂ)-s*mask σ a-mask (fun j=> -(σ j*σ (twice half j))/2) a‖≤
        (Fintype.card (Freq K):ℝ)*(((B+2)/2)/s) := by
  classical
  obtain ⟨w,center⟩:=half (π c)
  have kcard:1<Fintype.card (AddChar K ℂ) := by rwa [AddChar.card_eq]
  obtain ⟨χ,hχ⟩:=Fintype.exists_ne_of_one_lt_card kcard 0
  let j₀:Freq K:=⟨χ,hχ⟩
  have : Nonempty (Freq K):=⟨j₀⟩
  let f:=twice half
  let x (j:Freq K):ℝ:=(coeff C π w j.val).re
  have law (j:Freq K) : |x j^2+x (f j)-s^2|≤B := by
    have h:=centered_law C c stable π onto w center j.val j.property
    rw [root]
    exact h.trans bound
  obtain ⟨σ,unit,rate⟩:=sign_expansion_bounded f x s B nn big law
  let v (j:Freq K):ℝ:= -(σ j*σ (f j))/2
  have rate' (j:Freq K) : |x j-σ j*s-v j|≤((B+2)/2)/s := by
    simpa only [v,neg_div,sub_neg_eq_add] using rate j
  obtain ⟨a,slope⟩:=large_mask σ unit j₀
  let z:ℤ:=(Fintype.card K:ℤ)*pop C π w a-C.card
  have data : mask x a=(z:ℂ) := by
    dsimp only [mask,x,z]
    simp_rw [coeff_real C c stable π w center]
    push_cast
    exact centered_inversion C π w a
  refine ⟨σ,a,z,unit,slope,?_⟩
  rw [←data]
  exact mask_error x σ v s (((B+2)/2)/s) rate' a


/-- In any nontrivial odd quotient, the integer imbalance of at least one
fiber is approximated by a nonzero amplitude times √m plus a fixed correction.
Both amplitudes depend only on the finite sign pattern and the chosen fiber. -/
theorem integer_signal (C:Finset G) (c:G) (stable:reflectedPart C c=C)
    (holes:(univ\(C+C)).card≤9) (size:C.card^2≤2*Fintype.card G)
    (π:G→+K) (onto:Function.Surjective π) (half:∀ z:K,∃ u,u+u=z)
    (non:1<Fintype.card K) (s:ℝ) (big:42≤s) (root:s^2=C.card) :
    ∃ (σ:Freq K→ℝ) (a:K) (z:ℤ), (∀ j,σ j=1 ∨ σ j= -1) ∧
      1≤‖mask σ a‖ ∧
      ‖(z:ℂ)-s*mask σ a-mask (fun j=> -(σ j*σ (twice half j))/2) a‖≤
        (Fintype.card (Freq K):ℝ)*(21/s) := by
  have sr:(C.card:ℝ)^2≤2*Fintype.card G := by exact_mod_cast size
  have hr:((univ\(C+C)).card:ℝ)≤9 := by exact_mod_cast holes
  have h:=integer_signal_bounded C c stable 40 (by norm_num) (by linarith only [sr,hr])
    π onto half non s (by linarith only [big]) root
  simpa only [show ((40:ℝ)+2)/2=21 by norm_num] using h

#print axioms integer_signal_bounded
#print axioms integer_signal
#print axioms centered_inversion
end Green33CoreSpectrum
