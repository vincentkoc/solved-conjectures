import Erdos478BirthdayProductBound
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A uniform sample without replacement has an explicit collision-free
tail at every size, determined by a lower bound on the entire image deficit. -/
namespace Erdos478.BirthdayBounds
open Finset
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (V : Finset α) (f : α → β)

noncomputable def survival (h : ℕ) : ℝ := (collisionFree V f h).card/(V.card.choose h : ℝ)

theorem without_replacement_bound {d h : ℕ} (room : 2*d≤V.card) (deficit : (V.image f).card+d≤V.card)
    (two : 2≤h) (fits : h≤V.card) :
    survival V f h≤(1-((h : ℝ)*(h-1))/((V.card : ℝ)*(V.card-1)))^d := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ,h=k+2 := ⟨h-2,by omega⟩
  subst h
  let N := V.card
  let M := N*(N-1)
  let H := (k+2)*(k+1)
  have pos : 0<N := by dsimp [N];omega
  have sub : H≤M := Nat.mul_le_mul fits (by dsimp [N];omega)
  have mp : 0<M := Nat.mul_pos pos (by dsimp [N];omega)
  have hp : 0<N.choose (k+2) := Nat.choose_pos fits
  have b := actual_pair_envelope V f pos room deficit (k+2)
  have prod := pair_product_bound N d k room fits
  have all : M^d*(collisionFree V f (k+2)).card≤(M-H)^d*N.choose (k+2) :=
    (Nat.mul_le_mul_left _ b).trans prod
  have real : (M : ℝ)^d*((collisionFree V f (k+2)).card : ℝ)≤((M : ℝ)-H)^d*(N.choose (k+2) : ℝ) := by
    have v : ((M^d*(collisionFree V f (k+2)).card : ℕ) : ℝ)≤(((M-H)^d*N.choose (k+2) : ℕ) : ℝ) := by exact_mod_cast all
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub sub] using v
  have ratio : survival V f (k+2)≤(((M : ℝ)-H)/M)^d := by
    change _/(N.choose (k+2) : ℝ)≤_
    rw [div_pow,div_le_div_iff₀ (by exact_mod_cast hp) (pow_pos (by exact_mod_cast mp) _)]
    linarith only [real]
  have denom : (M : ℝ)=(N : ℝ)*(N-1) := by dsimp [M];rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  have term : ((M : ℝ)-H)/M=1-(((k+2:ℕ):ℝ)*(((k+2:ℕ):ℝ)-1))/((N:ℝ)*(N-1)) := by
    rw [sub_div,div_self (by exact_mod_cast mp.ne'),denom]
    dsimp [H];push_cast;ring
  exact term ▸ ratio

theorem exponential_survival {d h : ℕ} (room : 2*d≤V.card) (deficit : (V.image f).card+d≤V.card)
    (two : 2≤h) (fits : h≤V.card) :
    survival V f h≤Real.exp (-(d:ℝ)*((h:ℝ)*(h-1))/((V.card:ℝ)*(V.card-1))) := by
  let z := ((h:ℝ)*(h-1))/((V.card:ℝ)*(V.card-1))
  have hn : (2:ℝ)≤h := by exact_mod_cast two
  have fit : (h:ℝ)≤V.card := by exact_mod_cast fits
  have dp : 0<(V.card:ℝ)*(V.card-1) := mul_pos (by linarith) (by linarith)
  have le : z≤1 := (div_le_one dp).mpr (mul_le_mul fit (by linarith) (by linarith) (by positivity))
  have e : 1-z≤Real.exp (-z) := by linarith only [Real.add_one_le_exp (-z)]
  calc survival V f h≤(1-z)^d := without_replacement_bound V f room deficit two fits
       _≤(Real.exp (-z))^d := pow_le_pow_left₀ (sub_nonneg.mpr le) e _
       _=_ := by rw [←Real.exp_nat_mul];congr 1;dsimp [z];ring

#print axioms survival
#print axioms without_replacement_bound
#print axioms exponential_survival
end Erdos478.BirthdayBounds
