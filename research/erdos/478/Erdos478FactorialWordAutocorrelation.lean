import Erdos478QuadraticFactorialWords
import Mathlib.Algebra.Polynomial.Roots

/-! In the shifted factorial autocorrelation polynomial the smallest
offset supplies a simple root, even when other offsets coincide. -/
namespace Erdos478.FactorialSignWords
open Finset Polynomial
open scoped BigOperators Polynomial Classical
variable (p : ℕ) [Fact p.Prime]

def offsetRoot (b : ℕ × ℕ) : ZMod p := -((b.1+b.2+1:ℕ):ZMod p)

noncomputable def corrPoly (S : Finset ℕ) (h : ℕ) : (ZMod p)[X] :=
  ∏ b∈S ×ˢ range h,(X-C (offsetRoot p b))

theorem corr_degree (S : Finset ℕ) (h : ℕ) : (corrPoly p S h).natDegree=S.card*h := by
  rw [corrPoly,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

theorem corr_evaluation (S : Finset ℕ) (n h : ℕ) (room : ∀ i∈S,n+i+h<p) :
    word p S (n:ZMod p)*word p S ((n+h:ℕ):ZMod p)=quadraticChar (ZMod p) ((corrPoly p S h).eval n) := by
  rw [word_steps p S n h room]
  simp only [corrPoly,eval_prod,map_prod,prod_product,eval_sub,eval_X,eval_C,offsetRoot,sub_neg_eq_add,Nat.cast_add,Nat.cast_one,add_assoc]

theorem minimum_root_unique (S : Finset ℕ) (ne : S.Nonempty) {h : ℕ} (ph : 0<h)
    (room : ∀ i∈S,i+h<p) (b : ℕ × ℕ) (hb : b∈S ×ˢ range h) :
    offsetRoot p b=offsetRoot p (S.min' ne,0) ↔ b=(S.min' ne,0) := by
  refine ⟨fun eq ↦ ?_,fun eq ↦ congrArg _ eq⟩
  obtain ⟨hi,hj⟩ := mem_product.mp hb
  have lo := min'_le S b.1 hi
  have bound := room _ hi
  have br : b.2<h := mem_range.mp hj
  have casts : ((b.1+b.2+1:ℕ):ZMod p)=((S.min' ne+0+1:ℕ):ZMod p) := neg_inj.mp eq
  have nums := congrArg ZMod.val casts
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at nums
  exact Prod.ext (by omega) (by omega)

theorem minimum_simple_root (S : Finset ℕ) (ne : S.Nonempty) {h : ℕ} (ph : 0<h) (room : ∀ i∈S,i+h<p) :
    (corrPoly p S h).rootMultiplicity (offsetRoot p (S.min' ne,0))=1 := by
  classical
  let b := (S.min' ne,0)
  let B := S ×ˢ range h
  let r := offsetRoot p b
  have hb : b∈B := mem_product.mpr ⟨min'_mem S ne,mem_range.mpr ph⟩
  let g := fun v ↦ (X-C (offsetRoot p v) : (ZMod p)[X])
  let Q := ∏ v∈B.erase b,g v
  have nq : ¬Q.IsRoot r := by
    change (∏ v∈B.erase b,g v).eval r ≠ 0
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro v hv
    have diff := (minimum_root_unique p S ne ph room v (mem_erase.mp hv).2).not.mpr (mem_erase.mp hv).1
    simpa only [g,eval_sub,eval_X,eval_C,sub_ne_zero] using Ne.symm diff
  have nonzero : Q≠0 := fun eq ↦ nq (by simp [eq])
  have whole : corrPoly p S h=(X-C r)*Q := (mul_prod_erase B g hb).symm
  rw [whole,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) nonzero),rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero nq,Nat.add_zero]

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.offsetRoot
#print axioms Erdos478.FactorialSignWords.corrPoly
#print axioms Erdos478.FactorialSignWords.corr_degree
#print axioms Erdos478.FactorialSignWords.corr_evaluation
#print axioms Erdos478.FactorialSignWords.minimum_root_unique
#print axioms Erdos478.FactorialSignWords.minimum_simple_root
