import Green53DifferenceMaskEnergy
import Green53CriticalHalfMasks

/-! # Products for complementary half masks -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem paired_choices {a b r : ℝ} (ha : 0≤a) (hb : 0≤b) (hr : 0≤r)
    (both : a+b≤2*r) (K : ℕ) (parity : Even K ∨ a=b) :
    (∏ i : Fin K,if i.val<K/2 then a else b)≤r^K := by
  classical
  rcases parity with ⟨j,rfl⟩|rfl
  · rw [Fin.prod_univ_add]
    have l (i : Fin j) : (Fin.castAdd j i).val<(j+j)/2 := by
      change i.val<(j+j)/2
      omega
    have h (i : Fin j) : ¬(Fin.natAdd j i).val<(j+j)/2 := by
      change ¬j+i.val<(j+j)/2
      omega
    simp only [if_pos (l _),if_neg (h _),prod_const,card_univ,Fintype.card_fin]
    have sq := mul_le_mul both both (add_nonneg ha hb) (by positivity)
    have ab : a*b≤r*r := by nlinarith [sq_nonneg (a-b)]
    rw [←mul_pow,pow_add,←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg ha hb) ab _
  · simp only [ite_self,prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ ha (by linarith) _

theorem proper_mask_bound {K : ℕ} (three : 3≤K) (H : Submodule F (Cube K)) (proper : H≠⊤)
    (p : ℝ) (bound : p≤((1+1/(Fintype.card H:ℝ))/4)^K) :
    (Fintype.card (Cube K):ℝ)*Fintype.card H*p≤1 := by
  let h : ℝ := Fintype.card H
  have one : 1≤h := by dsimp [h]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card H)
  have small : 2*h≤(2:ℝ)^K := by dsimp [h]; exact_mod_cast proper_binary_size H proper
  have rate := upper_proper_rate three one small
  have wm : (Fintype.card (Cube K):ℝ)=(2:ℝ)^K := by simp [Fintype.card_pi,ZMod.card]
  rw [wm]
  change 2^K*h*p≤1
  apply (mul_le_mul_of_nonneg_left bound (show 0≤(2:ℝ)^K*h by positivity)).trans
  change 2^K*h*((1+1/h)/4)^K≤1
  rw [div_pow,←mul_div_assoc,div_le_one (by positivity)]
  have e4 : (4:ℝ)^K=(2:ℝ)^K*2^K := by rw [←mul_pow]; norm_num
  rw [e4,mul_assoc]
  exact mul_le_mul_of_nonneg_left rate (by positivity)

theorem balanced_choices {K : ℕ} (three : 3≤K) (S T : Finset (Cube K))
    (hs : 2*S.card=Fintype.card (Cube K)) (ht : 2*T.card=Fintype.card (Cube K))
    (off : ∀ u : Cube K,u≠0 → 2*(overlap_count S u+overlap_count T u)≤Fintype.card (Cube K))
    (parity : Even K ∨ S=T) :
    balanced_product (fun i : Fin K => if i.val<K/2 then S else T) := by
  intro H
  classical
  by_cases top : H=⊤
  · subst H
    have size : Fintype.card (⊤:Submodule F (Cube K))=2^K := by
      rw [Fintype.card_congr (Submodule.topEquiv (R:=F) (M:=Cube K)).toEquiv]
      simp [Fintype.card_pi,ZMod.card]
    have every (i : Fin K) : overlap_energy (if i.val<K/2 then S else T) ⊤=1/4 := by
      split <;> first | exact energy_full S hs | exact energy_full T ht
    simp only [mask_product,every,prod_const,card_univ,Fintype.card_fin,size,Nat.cast_pow,Nat.cast_ofNat]
    simp only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,←mul_pow]
    norm_num
  · apply proper_mask_bound three H top
    let r := (1+1/(Fintype.card H:ℝ))/4
    have sum := energy_paired S T hs ht off H
    have prod := paired_choices (a:=overlap_energy S H) (b:=overlap_energy T H) (r:=r)
      (by unfold overlap_energy; positivity) (by unfold overlap_energy; positivity)
      (by dsimp [r]; positivity) (by dsimp [r]; linarith) K
      (parity.imp_right fun h => congrArg (fun U => overlap_energy U H) h)
    apply le_trans _ prod
    apply le_of_eq
    unfold mask_product
    apply prod_congr rfl
    intro i _
    by_cases h : i.val<K/2 <;> simp [h]

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.paired_choices
#print axioms Green53CriticalPairCodimension.proper_mask_bound
#print axioms Green53CriticalPairCodimension.balanced_choices
