import CunninghamBonferroniProduct

/-! The upper Bonferroni weight majorizes the sifted sample pointwise, and
its mean differs from the true product by the odd block weight. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset BrunBlocks
open scoped Classical
noncomputable section

private def flag (B : (q : ℕ) → Finset (ZMod q)) (n q : ℕ) : ℝ :=
  if (n : ZMod q) ∈ B q then 1 else 0

private theorem flag_product (B : (q : ℕ) → Finset (ZMod q)) (n : ℕ) (T : Finset ℕ) :
    (∏ q∈T, flag B n q) = intersection T B n := by
  classical
  by_cases yes : ∀ q∈T,(n : ZMod q) ∈ B q
  · rw [intersection,if_pos yes]
    exact prod_eq_one (fun q h => if_pos (yes q h))
  · rw [intersection,if_neg yes]
    push Not at yes
    obtain ⟨q,h,no⟩ := yes
    exact prod_eq_zero h (if_neg no)

private theorem upper_at (Q : Finset ℕ) (r : ℕ) (B : (q : ℕ) → Finset (ZMod q)) (n : ℕ) :
    (if (hits Q B n).card=0 then (1:ℝ) else 0) ≤
      loc Q r false (fun T => intersection T B n) := by
  classical
  have prob (q) (_ : q∈Q) : 0 ≤ flag B n q ∧ flag B n q ≤ 1 := by
    dsimp [flag];split <;> norm_num
  have h := survival_le_block Q (flag B n) r prob
  simp_rw [flag_product] at h
  refine le_trans ?_ h
  split
  next clear =>
    have empty := card_eq_zero.mp clear
    have one : (∏ q∈Q,(1-flag B n q)) = 1 := by
      apply prod_eq_one
      intro q hq
      have no : (n : ZMod q) ∉ B q := fun mem =>
        notMem_empty q (empty ▸ (mem_filter.mpr ⟨hq,mem⟩ : q ∈ hits Q B n))
      simp [flag,no]
    exact one.ge
  next => exact prod_nonneg fun q hq => sub_nonneg.mpr (prob q hq).2

theorem upper_sample {ι : Type*} [Fintype ι] (P : Finset ℕ) (Q : ι → Finset ℕ)
    (r : ι → ℕ) (B : (q : ℕ) → Finset (ZMod q)) :
    ((P.filter (fun n => ∀ i, (hits (Q i) B n).card=0)).card : ℝ) ≤
      ∑ n∈P, ∏ i,loc (Q i) (r i) false (fun T => intersection T B n) := by
  classical
  rw [←sum_boole]
  apply sum_le_sum
  intro n _
  have part (i : ι) := upper_at (Q i) (r i) B n
  have nn (i : ι) : 0 ≤ loc (Q i) (r i) false (fun T => intersection T B n) := by
    refine le_trans ?_ (part i)
    split <;> norm_num
  split
  next clean => exact one_le_prod fun i _ => by simpa [clean i] using part i
  next => exact prod_nonneg (s:=univ) fun i _ => nn i

theorem block_mass_upper {ι : Type*} [Fintype ι] (U A ε : ι → ℝ)
    (nn : ∀ i,0 ≤ U i) (ep : ∀ i,0 ≤ ε i ∧ ε i ≤ 1)
    (total : ∑ i,ε i ≤ 1/2) (bound : ∀ i, (1-ε i)*U i ≤ A i) :
    (∏ i,U i) ≤ 2*(∏ i,A i) := by
  have h := prod_le_prod (s:=univ) (fun i _ => mul_nonneg (sub_nonneg.mpr (ep i).2) (nn i))
    (fun i _ => bound i)
  rw [prod_mul_distrib] at h
  have union := product_complement (univ : Finset ι) ε (fun i _ => ep i)
  have half : (1/2:ℝ) ≤ ∏ i,(1-ε i) := by linarith only [total,union]
  have nnU : 0 ≤ ∏ i,U i := prod_nonneg fun i _ => nn i
  have hhalf := mul_le_mul_of_nonneg_right half nnU
  linarith only [h,hhalf]

#print axioms upper_sample
#print axioms block_mass_upper
end
end CunninghamChain.PrimeModulusSieve
