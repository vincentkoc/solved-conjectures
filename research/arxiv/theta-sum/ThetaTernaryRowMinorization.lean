import ThetaTernaryMarginalDensity
import ThetaTernaryPeriodicBias

/-! Every odd-target ternary residue row dominates half the uniform unit law. -/
namespace Arxiv.«2501.03234».ThetaTernaryRowMinorization
open Finset ThetaFiniteSummandDensity ThetaTernaryResidueKernel ThetaTernaryPeriodicBias ThetaConditionalRows
noncomputable section
open scoped Classical
variable {M : ℕ} [NeZero M]
abbrev R (M : ℕ) := ZMod M

private def pairs (t : R M) : Finset (R M×R M) :=
  univ.filter (fun z => IsUnit z.1 ∧ IsUnit z.2 ∧ IsUnit (t-z.1-z.2))

theorem weighted (u : R M) (f : R M → ℝ) :
    ∑ t∈rows u,f (t.1:R M)=∑ a : R M,unitIndicator (R M) a*(f a*completions (R M) u a) := by
  classical
  have h := sum_bij (s:=rows u) (t:=pairs u) (f:=fun t : T M => f (t.1:R M))
    (g:=fun z : R M × R M => f z.1)
    (fun t _ => ((t.1:R M),(t.2.1:R M))) (by
      intro t ht
      have hh := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _,t.1.isUnit,t.2.1.isUnit,
        by rw [show u-(t.1:R M)-(t.2.1:R M)=(t.2.2:R M) by linear_combination -hh];exact t.2.2.isUnit⟩)
    (by
      rintro ⟨a,b,c⟩ hx ⟨d,e,g⟩ hy he
      have ha : a=d := Units.ext (congrArg Prod.fst he)
      have hb : b=e := Units.ext (congrArg Prod.snd he)
      subst d
      subst e
      have hx := (mem_filter.mp hx).2
      have hy := (mem_filter.mp hy).2
      have hc : c=g := Units.ext (by
        change (a:R M)+b+c=u at hx
        change (a:R M)+b+g=u at hy
        linear_combination hx-hy)
      rw [hc])
    (by
      rintro ⟨a,b⟩ hz
      obtain ⟨ha,hb,hc⟩ := (mem_filter.mp hz).2
      refine ⟨(ha.unit,hb.unit,hc.unit),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simp only [IsUnit.unit_spec]
        ring
      · simp only [IsUnit.unit_spec])
    (fun _ _ => rfl)
  rw [h]
  simp only [pairs,sum_filter,Fintype.sum_prod_type,completions,mul_sum,unitIndicator]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp_all

theorem units (f : R M → ℝ) :
    ∑ a : R M,unitIndicator (R M) a*f a=∑ a : U M,f a := by
  let A := (univ : Finset (R M)).filter IsUnit
  have h : ∑ a : U M,f a=∑ a∈A,f a := by
    apply sum_bij (s:=univ) (t:=A) (f:=fun a : U M => f (a:R M)) (g:=f) (fun a _ => (a:R M))
    · intro a _;exact mem_filter.mpr ⟨mem_univ _,a.isUnit⟩
    · intro a _ b _ he;exact Units.ext he
    · intro a ha;exact ⟨(mem_filter.mp ha).2.unit,mem_univ _,IsUnit.unit_spec _⟩
    · intros;rfl
  rw [h]
  simp [A,unitIndicator,sum_filter,ite_mul]

theorem image_density (n : ℕ) (g : ℕ → ℝ) :
    image M g n=unitMean M (fun a => density (R M) (n:R M) (a:R M)*g a) := by
  have hu := units (M:=M) (fun _ => (1:ℝ))
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,ZMod.card_units_eq_totient] at hu
  change unitCount (R M)=(M.totient:ℝ) at hu
  have ht := weighted (M:=M) (n:R M) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at ht
  change ((rows (n:R M)).card:ℝ)=total (R M) (n:R M) at ht
  rw [ThetaTernaryPeriodicBias.image,rowMean,weighted (n:R M) (fun z => g z.val),units,ht,unitMean]
  simp only [ZMod.natCast_zmod_val,density,hu]
  simp only [sum_div]
  apply sum_congr rfl
  intro a _
  have hφ : (M.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  by_cases hz : total (R M) (n:R M)=0
  · simp [hz]
  · field_simp

theorem half (n : ℕ) (hn : Odd n) (g : ℕ → ℝ) (hg : ∀ i,0≤g i) :
    unitMean M g/2 ≤ ThetaTernaryPeriodicBias.image M g n := by
  rw [image_density,unitMean,unitMean,div_right_comm,sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (α:=ℝ) _)
  apply sum_le_sum
  intro a _
  have hc : (a:R M).val.Coprime M := (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  have hh := ThetaTernaryMarginalDensity.uniform n (a:R M).val hn hc
  linarith only [mul_le_mul_of_nonneg_right hh (hg (a:R M).val)]

#print axioms weighted
#print axioms image_density
#print axioms half
end
end Arxiv.«2501.03234».ThetaTernaryRowMinorization
