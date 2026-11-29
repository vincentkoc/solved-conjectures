import Green53StarSyndromeAvoidance

/-! # The first moment over all linear quotients and independent bases -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

noncomputable local instance (n d : ℕ) : Fintype (Cube n →ₗ[F] Cube d) := Fintype.ofInjective (fun Q : Cube n →ₗ[F] Cube d => (Q : Cube n → Cube d)) DFunLike.coe_injective

def all_columns {K n : ℕ} (b : Fin K → Frame n) (d : ℕ) : Prop :=
  ∀ Q : Cube n →ₗ[F] Cube d, Function.Surjective Q → ∃ i, Function.Surjective (fun j => Q (column (b i) j))

theorem quotient_count (n d : ℕ) :
    Fintype.card (Cube n →ₗ[F] Cube d)≤(2^d)^n := by
  classical
  let f (Q : Cube n →ₗ[F] Cube d) (j : Fin n) := Q (unit_word j)
  have inj : Function.Injective f := by
    intro Q L eqn
    apply LinearMap.ext
    intro x
    have decomp : ∑ j,x j • unit_word j=x := by funext j; simp [unit_word,Finset.sum_apply,Pi.single_apply]
    rw [←decomp,map_sum,map_sum]
    exact sum_congr rfl (fun j _ => by simp only [map_smul]; rw [show Q (unit_word j)=L (unit_word j) from congrFun eqn j])
  simpa [Fintype.card_pi,ZMod.card] using Fintype.card_le_of_injective f inj

theorem single_rate {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (surj : Function.Surjective Q) :
    ((bad_frames Q).card:ℝ) ≤ 4*(2^d)*(((2^d-1)/2^d)^n)*(Fintype.card (Frame n):ℝ) := by
  have M : (1:ℕ)≤2^d := Nat.one_le_two_pow
  have h := frame_trial Q surj
  have realH : ((bad_frames Q).card:ℝ)*((2:ℝ)^d)^n≤4*2^d*(2^d-1)^n*(Fintype.card (Frame n):ℝ) := by
    exact_mod_cast h
  calc
    _ ≤ (4*2^d*(2^d-1)^n*(Fintype.card (Frame n):ℝ))/((2:ℝ)^d)^n := (le_div_iff₀ (by positivity)).mpr realH
    _ = _ := by rw [div_pow]; ring

theorem tuple_rate (K n d : ℕ) :
    ((univ.filter fun b : Fin K → Frame n => ¬all_columns b d).card:ℝ) ≤
      (Fintype.card (Fin K → Frame n):ℝ)*(4*2^d)^K*(2^d*((2^d-1)/2^d)^K)^n := by
  classical
  let U := (univ : Finset (Cube n →ₗ[F] Cube d)).filter (fun Q : Cube n →ₗ[F] Cube d => Function.Surjective Q)
  let T (Q : Cube n →ₗ[F] Cube d) := Fintype.piFinset fun _ : Fin K => bad_frames Q
  have incl : (univ.filter fun b : Fin K → Frame n => ¬all_columns b d) ⊆ U.biUnion T := by
    intro b hb
    have no := (mem_filter.mp hb).2
    unfold all_columns at no
    push_neg at no
    obtain ⟨Q,onto,h⟩ := no
    refine mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨mem_univ _,onto⟩,Fintype.mem_piFinset.mpr fun i => ?_⟩
    have h' := h i
    unfold Function.Surjective at h'
    push_neg at h'
    obtain ⟨v,hv⟩ := h'
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  let bnd : ℝ := 4*2^d*(((2^d-1)/2^d)^n)*(Fintype.card (Frame n):ℝ)
  have single (Q) (hQ : Q∈U) : ((T Q).card:ℝ)≤bnd^K := by
    have h := single_rate Q (mem_filter.mp hQ).2
    have count : (T Q).card=(bad_frames Q).card^K := by simp [T,Fintype.card_piFinset]
    rw [count,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) h K
  have all := (card_le_card incl).trans card_biUnion_le
  have realAll := (Nat.cast_le (α:=ℝ)).mpr all
  rw [Nat.cast_sum] at realAll
  have many : (U.card:ℝ)≤((2:ℝ)^d)^n := by exact_mod_cast U.card_le_univ.trans (quotient_count n d)
  have non : (0:ℝ)≤(2:ℝ)^d-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  calc
    _ ≤ ∑ _Q∈U,bnd^K := realAll.trans (sum_le_sum single)
    _ = (U.card:ℝ)*bnd^K := by simp
    _ ≤ ((2:ℝ)^d)^n*bnd^K := mul_le_mul_of_nonneg_right many (by dsimp [bnd]; positivity)
    _ = _ := by simp [bnd,mul_pow,←pow_mul,Fintype.card_pi,Nat.mul_comm]; ring

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.all_columns
#print axioms Green53MedianAffineBlocking.quotient_count
#print axioms Green53MedianAffineBlocking.single_rate
#print axioms Green53MedianAffineBlocking.tuple_rate
