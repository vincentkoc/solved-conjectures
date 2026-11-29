import Green33RecoveryDecoder
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Counting assignments decoded from a small probe with few exceptions. -/
open Finset
open scoped BigOperators
namespace Green33LiftRecovery
variable {V G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def weight (u : V → G) := (univ.filter fun a => u a≠0).card

/-- A product enumerator bounds the entire Hamming ball without an entropy approximation. -/
theorem ball_weight (t : ℕ) {z : ℝ} (pos : 0 < z) (unit : z ≤ 1) :
    ((univ.filter fun u : V → G => weight u ≤ t).card : ℝ)*z^t ≤
      (1+((Fintype.card G : ℝ)-1)*z)^(Fintype.card V) := by
  classical
  let u (a : V) (g : G) : ℝ := if g≠0 then z else 1
  have prod (f : V → G) : z^weight f=∏ a,u a (f a) := by
    simp only [weight,u,prod_ite,prod_const,one_pow,mul_one]
  have row (a : V) : ∑ g,u a g=1+((Fintype.card G : ℝ)-1)*z := by
    rw [← add_sum_erase _ _ (mem_univ (0:G))]
    have one : u a 0=1 := by simp [u]
    rw [one]
    congr 1
    calc
      _ = ∑ _g ∈ univ.erase (0:G),z := sum_congr rfl fun g hg => if_pos (ne_of_mem_erase hg)
      _ = _ := by simp [card_erase_of_mem,Nat.cast_sub (Fintype.card_pos (α:=G))]
  let H := univ.filter fun f : V → G => weight f≤t
  calc
    (H.card:ℝ)*z^t = ∑ _f ∈ H,z^t := by simp
    _ ≤ ∑ f ∈ H,z^weight f := sum_le_sum fun f hf => pow_le_pow_of_le_one pos.le unit (mem_filter.mp hf).2
    _ ≤ ∑ f : V → G,z^weight f := sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ = ∏ a,∑ g,u a g := by simp_rw [prod]; simpa using sum_prod_piFinset (univ : Finset G) u
    _ = _ := by simp_rw [row]; simp

/-- Restrict to the probe and record the difference from the common
prediction. These data identify each word. -/
theorem code_count (P : Finset (V → G)) (S : Finset V) (D : (V → G) → V → G)
    (locality : ∀ f g, (∀ a∈S,f a=g a) → D f=D g) (t : ℕ)
    (near : ∀ f∈P,weight (f-D f)≤t) {z : ℝ} (pos : 0<z) (unit : z≤1) :
    (P.card : ℝ)*z^t ≤ (Fintype.card G : ℝ)^S.card*(1+((Fintype.card G : ℝ)-1)*z)^Fintype.card V := by
  classical
  let H := univ.filter fun u : V → G => weight u≤t
  let code (f : V → G) : (S → G) × (V → G) := (fun a => f a.val,f-D f)
  have inj : Function.Injective code := by
    intro f g eq
    have same : ∀ a∈S, f a=g a := fun a ha => congrFun (congrArg Prod.fst eq) ⟨a,ha⟩
    have err : f-D f=g-D g := congrArg Prod.snd eq
    rw [locality f g same] at err
    simpa only [sub_add_cancel] using congrArg (fun u => u+D g) err
  have inc : P.image code ⊆ univ ×ˢ H := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,near f hf⟩⟩
  have cnt := card_le_card inc
  rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fun,Fintype.card_coe] at cnt
  calc
    _ ≤ ((Fintype.card G : ℝ)^S.card*H.card)*z^t := mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
    _ = (Fintype.card G : ℝ)^S.card*(H.card*z^t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ball_weight t pos unit) (by positivity)
#print axioms ball_weight
#print axioms code_count
end Green33LiftRecovery
