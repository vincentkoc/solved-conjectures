import Green51IndependentMatchingTrials
import Green51SharedMatchingProducts

/-! # Signs for the six alternatives and the singleton probe -/

open scoped Pointwise

open Finset Green51SixBlocks Green51MatchingFrequency
open scoped BigOperators
namespace Green51SharedMarkStability

abbrev Mode := Option (Fin 20)
def pick : Mode → Fin 6 → Finset Edge
  | none,_ => matching 0
  | some u,k => trial u k

def probe : Mode → Finset Edge
  | none => ∅
  | some u => {innerEdge u 0}

def sampleSign (H M : Finset Edge) : ℚ := if sees H M then -1 else 1
def avgSign (H : Finset Edge) (m : Mode) : ℚ := 𝔼 k : Fin 6,sampleSign H (pick m k)

theorem trial_sign_bound (H : Finset Edge) (m : Mode) : |avgSign H m| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · calc
      (-1:ℚ) = 𝔼 _k : Fin 6,(-1:ℚ) := (Fintype.expect_const _).symm
      _ ≤ _ := expect_le_expect (fun k _ => by unfold sampleSign;split <;> norm_num)
  · calc
      _ ≤ 𝔼 _k : Fin 6,(1:ℚ) := by
        apply expect_le_expect
        intro k _
        unfold sampleSign
        split <;> norm_num
      _ = 1 := Fintype.expect_const _

theorem star_trial_sign (v : Site) (u : Fin 20) : |avgSign (starAt v) (some u)| ≤ 2/3 := by
  have point (k : Fin 6) : sampleSign (starAt v) (pick (some u) k) =
      1-2*(if sees (starAt v) (trial u k) then (1:ℚ) else 0) := by
    cases h : sees (starAt v) (trial u k) <;> norm_num [sampleSign,pick,h]
  unfold avgSign
  simp_rw [point]
  rw [expect_sub_distrib,←mul_expect,Fintype.expect_const,mean_sees]
  change |1-2*((visits u v:ℚ)/6)| ≤ 2/3
  rw [trial_visits]
  split <;> norm_num

private theorem weak_sign (m : Mode) (H : Finset Edge) (hit : sampleSign H (probe m)=-1) :
    avgSign H m ≤ 2/3 := by
  cases m with
  | none => norm_num [probe,sampleSign,sees] at hit
  | some u =>
    have hit0 : sees H (trial u 0)=true := by
      rw [first_singleton]
      by_contra no
      norm_num [sampleSign,probe,no] at hit
    have finite_check : ∀ f : Fin 6 → Bool, f 0=true →
        (𝔼 k : Fin 6,if f k then (-1:ℚ) else 1) ≤ 2/3 := by decide +kernel
    exact finite_check (fun k => sees H (trial u k)) hit0

theorem paired_trial_floor (a b : Mode) (H J : Finset Edge) (full : FullStar H)
    (touch : sampleSign H (probe a)*sampleSign J (probe b)=-1) :
    -(2/3:ℚ) ≤ avgSign H a*avgSign J b := by
  obtain ⟨v,rfl⟩ := full
  cases a with
  | none =>
    have unit : sampleSign (starAt v) (probe none)=1 := by simp [probe,sees,sampleSign]
    rw [unit,one_mul] at touch
    have always : avgSign (starAt v) none=-1 := by
      simp [avgSign,sampleSign,sees,pick,star_on_perfect,Fintype.expect_const]
    rw [always]
    linarith [weak_sign b J touch]
  | some u =>
    have bd := mul_le_mul (star_trial_sign v u) (trial_sign_bound J b) (abs_nonneg _) (by norm_num : (0:ℚ)≤2/3)
    rw [←abs_mul,mul_one] at bd
    exact (abs_le.mp bd).1

private theorem pair_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℚ) {i j : ι} (ij : i≠j)
    (one : ∀ b,b≠i → b≠j → f b=1) : (∏ b,f b)=f i*f j := by
  rw [←mul_prod_erase univ _ (mem_univ i)]
  congr 1
  exact prod_eq_single j (fun b hb n => one b (mem_erase.mp hb).1 n) (by simp [ij.symm])

theorem special_trial_floor {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ι → Finset Edge)
    (m : ι → Mode) (special : Special H) (touch : (∏ i,sampleSign (H i) (probe (m i)))=-1) :
    -(2/3:ℚ) ≤ ∏ i,avgSign (H i) (m i) := by
  obtain ⟨i,j,ij,_,_,someFull,others⟩ := special
  rw [pair_prod _ ij (fun b bi bj => by simp [others b bi bj,sampleSign,sees])] at touch
  rw [pair_prod _ ij (fun b bi bj => by simp [others b bi bj,avgSign,sampleSign,sees,Fintype.expect_const])]
  rcases someFull with h|h
  · exact paired_trial_floor _ _ _ _ h touch
  · rw [mul_comm] at touch ⊢
    exact paired_trial_floor _ _ _ _ h touch

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.trial_sign_bound
#print axioms Green51SharedMarkStability.star_trial_sign
#print axioms Green51SharedMarkStability.paired_trial_floor
#print axioms Green51SharedMarkStability.special_trial_floor
