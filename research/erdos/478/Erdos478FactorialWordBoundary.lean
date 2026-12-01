import Erdos478FactorialWordAutocorrelation
import Erdos478SimpleRootWordEstimate

/-! Only the final few representatives can wrap around a prime in a
fixed shift. Their contribution to a complete autocorrelation is bounded. -/
namespace Erdos478.FactorialSignWords
open Finset Polynomial
open scoped BigOperators Classical
variable (p : ℕ) [Fact p.Prime]

theorem upper_boundary (b : ℕ) : (univ.filter (fun x : ZMod p ↦ p≤x.val+b)).card≤b := by
  have le := card_le_card_of_injOn (s:=univ.filter (fun x : ZMod p ↦ p≤x.val+b)) (t:=Ico (p-b) p)
    ZMod.val (fun x hx ↦ mem_Ico.mpr ⟨by have := (mem_filter.mp hx).2;omega,ZMod.val_lt x⟩)
    (fun x _ y _ e ↦ ZMod.val_injective p e)
  exact le.trans (show (Ico (p-b) p).card≤b by rw [Nat.card_Ico];omega)

theorem abs_char (x : ZMod p) : |quadraticChar (ZMod p) x|≤1 := by
  by_cases hx : x=0
  · simp [hx]
  · rcases quadraticChar_dichotomy hx with e|e <;> simp [e]

theorem correlation_error (S : Finset ℕ) (K h : ℕ) (height : ∀ i∈S,i≤K) :
    |(∑ x : ZMod p,word p S x*word p S (x+h))-
      ∑ x : ZMod p,quadraticChar (ZMod p) ((corrPoly p S h).eval x)|≤2*(K+h:ℕ) := by
  let f := fun x : ZMod p ↦ word p S x*word p S (x+h)
  let g := fun x : ZMod p ↦ quadraticChar (ZMod p) ((corrPoly p S h).eval x)
  have each (x : ZMod p) : |f x-g x|≤ (if p≤x.val+(K+h) then 2 else 0) := by
    split_ifs with bad
    · have hf : |f x|=1 := by rw [show f x=_ from rfl,abs_mul,abs_word,abs_word,one_mul]
      have hg : |g x|≤1 := abs_char p ((corrPoly p S h).eval x)
      exact (abs_sub _ _).trans (by change |f x|+|g x|≤2;rw [hf];omega)
    · have eq := corr_evaluation p S x.val h (fun i hi ↦ by have := height i hi;omega)
      simp only [Nat.cast_add,ZMod.natCast_zmod_val] at eq
      change |word p S x*word p S (x+h)-quadraticChar (ZMod p) ((corrPoly p S h).eval x)|≤0
      rw [eq,sub_self,abs_zero]
  change |(∑ x,f x)-∑ x,g x|≤_
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ each x).trans ?_)
  rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
  have size : ((univ.filter (fun x : ZMod p ↦ p≤x.val+(K+h))).card:ℤ)≤(K+h:ℕ) := by exact_mod_cast upper_boundary p (K+h)
  linarith

theorem positive_lag_bound (S : Finset ℕ) (ne : S.Nonempty) (K h H : ℕ) (height : ∀ i∈S,i≤K) (ph : 0<h)
    (room : K+h<p) (large : characterThreshold (S.card*h) H≤p) :
    (H:ℤ)*|∑ x : ZMod p,word p S x*word p S (x+h)|≤p+2*H*(K+h:ℕ) := by
  let a := offsetRoot p (S.min' ne,0)
  let T := ∑ x : ZMod p,word p S x*word p S (x+h)
  let U := ∑ x : ZMod p,quadraticChar (ZMod p) ((corrPoly p S h).eval x)
  have poly : (H:ℤ)*|U|≤p := simple_sum_bound _ H p large _ (corr_degree p S h).le a
    (minimum_simple_root p S ne ph (fun i hi ↦ by have := height i hi;omega))
  have err : |T-U|≤2*(K+h:ℕ) := correlation_error p S K h height
  have tri : |T|≤|T-U|+|U| := by simpa only [sub_add_cancel] using abs_add_le (T-U) U
  have le := mul_le_mul_of_nonneg_left (tri.trans (add_le_add err (le_refl _))) (by positivity : (0:ℤ)≤H)
  change (H:ℤ)*|T|≤_
  nlinarith only [le,poly]

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.upper_boundary
#print axioms Erdos478.FactorialSignWords.abs_char
#print axioms Erdos478.FactorialSignWords.correlation_error
#print axioms Erdos478.FactorialSignWords.positive_lag_bound
