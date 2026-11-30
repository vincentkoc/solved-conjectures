import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic

/-! Uniform exponential height for any bounded power word in a fixed
tuple of algebraic integers and for the norm of a difference of two words. -/
namespace Erdos478.MultiplicativeErasures
open NumberField Finset
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem norm_natAbs_le_house {z : 𝓞 K} :
    ((Algebra.norm ℤ z).natAbs : ℝ)≤house (z:K)^Module.finrank ℚ K := by
  let σ : K →+* ℂ := Classical.choice inferInstance
  have bound := norm_norm_le_norm_mul_house_pow (z:K) σ
  have hz : ((Algebra.norm ℤ z).natAbs : ℝ)=‖Algebra.norm ℚ (z:K)‖ := by
    rw [←Algebra.coe_norm_int,←Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_intCast,Nat.cast_natAbs,Int.cast_abs]
  rw [hz]
  refine bound.trans ((mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ)
    (pow_nonneg (house_nonneg _) _)).trans_eq ?_)
  rw [←pow_succ',Nat.sub_add_cancel (show 1≤Module.finrank ℚ K from Module.finrank_pos)]

def powerWord {s : ℕ} (x : Fin s → 𝓞 K) (u : Fin s → ℕ) : 𝓞 K := ∏ i,x i^(u i)

theorem power_word_height {s : ℕ} (x : Fin s → 𝓞 K) :
    ∃ C : ℕ,0<C ∧ ∀ B (u v : Fin s → ℕ), (∀ i,u i≤B) → (∀ i,v i≤B) →
      (Algebra.norm ℤ (powerWord x u-powerWord x v)).natAbs≤C^(B+1) := by
  classical
  let M : ℕ := univ.sup (fun i => ⌈house (x i:K)⌉₊)+1
  have hm : 1≤(M:ℝ) := by exact_mod_cast (Nat.le_add_left 1 _)
  have cap (i : Fin s) : house (x i:K)≤M := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (Nat.le.step (le_sup (f:=fun j => ⌈house (x j:K)⌉₊) (mem_univ i)))
  let D := Module.finrank ℚ K
  let C := (2*M^s)^D
  have Mpos : 0<M := by dsimp [M];omega
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro B u v hu hv
  have word (a : Fin s → ℕ) (h : ∀ i,a i≤B) : house (powerWord x a:K)≤((M:ℝ)^s)^B := by
    change ‖canonicalEmbedding K (algebraMap (𝓞 K) K (∏ i,x i^(a i)))‖≤_
    simp only [map_prod,map_pow]
    calc
      _≤∏ i,‖canonicalEmbedding K ((x i:K))^(a i)‖ := norm_prod_le _ _
      _≤∏ _ : Fin s,(M:ℝ)^B := by
        apply prod_le_prod (fun _ _ => norm_nonneg _)
        intro i _
        exact (norm_pow_le _ _).trans ((pow_le_pow_left₀ (house_nonneg _) (cap i) _).trans
          (pow_le_pow_right₀ hm (h i)))
      _=_ := by simp [←pow_mul,Nat.mul_comm B s]
  let z := powerWord x u-powerWord x v
  have diff : house (z:K)≤2*((M:ℝ)^s)^B := by
    change ‖canonicalEmbedding K (algebraMap (𝓞 K) K (powerWord x u-powerWord x v))‖≤_
    rw [map_sub,map_sub]
    exact (norm_sub_le ..).trans (by change house (powerWord x u:K)+house (powerWord x v:K)≤_;linarith [word u hu,word v hv])
  have base : 1≤(M:ℝ)^s := one_le_pow₀ hm
  have grow : 2*((M:ℝ)^s)^B≤(2*(M:ℝ)^s)^(B+1) := by
    rw [pow_succ']
    apply mul_le_mul (by linarith : (2:ℝ)≤2*(M:ℝ)^s)
      (pow_le_pow_left₀ (by positivity) (by linarith : (M:ℝ)^s≤2*(M:ℝ)^s) B) <;> positivity
  have final := (norm_natAbs_le_house (z:=z)).trans (pow_le_pow_left₀ (house_nonneg _) (diff.trans grow) D)
  change (Algebra.norm ℤ z).natAbs≤C^(B+1)
  apply (Nat.cast_le (α:=ℝ)).mp
  simpa only [C,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,←pow_mul,Nat.mul_comm D (B+1)] using final

#print axioms norm_natAbs_le_house
#print axioms power_word_height
end
end Erdos478.MultiplicativeErasures
