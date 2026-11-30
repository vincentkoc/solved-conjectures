import EmirpFirstLastDigitMass

/-! Exact orientation frequencies for the nine possible first digits of a prime. -/
namespace Emirp.Orientation
open Finset Filter Real
open scoped Topology

def endings : Finset ℕ := {1,3,7,9}

private theorem mem_endings {d : ℕ} (small : d<10) : d∈endings ↔ d.Coprime 10 := by
  interval_cases d <;> decide

noncomputable def digitRate (b : ℕ) := ∑ d∈endings, pairRate b d

private theorem row_split {b k : ℕ} (pos : 0<b) (large : 10<10^k) :
    row smaller b k=∑ d∈endings,row (side false d) b k := by
  classical
  let A := Ico (b*10^k) ((b+1)*10^k)
  let S := A.filter fun n => n.Prime ∧ smaller n
  have inside (n : ℕ) (h : n∈S) : n%10∈endings := by
    obtain ⟨win,p,_⟩ := mem_filter.mp h
    have gt : 10<n := (large.trans_le (Nat.le_mul_of_pos_left _ pos)).trans_le (mem_Ico.mp win).1
    have primeUnit := p.coprime_iff_not_dvd.mpr (show ¬n∣10 from fun dv =>
      gt.not_ge (Nat.le_of_dvd (by decide) dv))
    apply (mem_endings (Nat.mod_lt _ (by decide))).mpr
    change Nat.gcd (n%10) 10=1
    rwa [← Nat.gcd_rec,Nat.gcd_comm]
  have split := card_eq_sum_card_fiberwise (s:=S) (t:=endings) (f:=fun n => n%10)
    (fun n h => inside n h)
  have each (d : ℕ) : (S.filter (fun n => n%10=d)).card=row (side false d) b k := by
    unfold row block
    apply congrArg Finset.card
    ext n
    simp only [S,A,mem_filter,side,Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨⟨win,pr,sm⟩,e⟩
      exact ⟨win,pr,e,sm⟩
    · rintro ⟨win,pr,e,sm⟩
      exact ⟨⟨win,pr,sm⟩,e⟩
  rw [← Finset.sum_congr rfl (fun d (_ : d∈endings) => each d)]
  rw [← split]
  unfold row block
  apply congrArg Finset.card
  ext n
  simp [S,A]

theorem digit_block_limit (ap : ProgressionCounts) {b : ℕ} (pos : 0<b) (bd : b<10) :
    Tendsto (fun k : ℕ => (row smaller b k:ℝ)*weight k) atTop (𝓝 (digitRate b)) := by
  have pieces (d : ℕ) (hd : d∈endings) : Tendsto (fun k : ℕ => (row (side false d) b k:ℝ)*weight k)
      atTop (𝓝 (pairRate b d)) := by
    have small : d<10 := by
      simp [endings] at hd
      omega
    exact pair_limit ap pos bd small ((mem_endings small).mp hd)
  have sum := tendsto_finsetSum endings pieces
  apply sum.congr'
  have grow : Tendsto (fun k : ℕ => 10^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ))
  filter_upwards [grow.eventually_gt_atTop 10] with k lt
  simp only [row_split pos lt,Nat.cast_sum,sum_mul]

theorem digit_prime_fraction (ap : ProgressionCounts) {b : ℕ} (pos : 0<b) (bd : b<10) :
    Tendsto (fun k : ℕ => (row smaller b k:ℝ)/row (fun _ => True) b k)
      atTop (𝓝 (digitRate b)) := by
  have allP : asymptotic (fun _ => True) 1 := by
    have u : (fun n : ℕ => n%1=0)=(fun _ => True) := by
      funext n
      exact propext ⟨fun _ => trivial,fun _ => Nat.mod_one n⟩
    have h := ap 1 0 (by decide) (by decide) (by decide)
    rw [u] at h
    simpa only [Nat.totient_one,Nat.cast_one,div_one] using h
  have lim := (scaled_block allP (a:=b) (b:=b+1) pos (Nat.le_succ b)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ)))
  have total : Tendsto (fun k : ℕ => (row (fun _ => True) b k:ℝ)*weight k) atTop (𝓝 1) := by
    simpa only [row,weight,mul_div_assoc,Function.comp_def,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_mul] using lim
  have res := (digit_block_limit ap pos bd).div total one_ne_zero
  rw [div_one] at res
  apply res.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k gt
  have big : 1<(10^k:ℕ) := Nat.one_lt_pow gt.ne' (by decide)
  have nz : weight k≠0 := (div_pos (log_pos (by exact_mod_cast big)) (by positivity)).ne'
  change (_*weight k)/(_*weight k)=_
  exact mul_div_mul_right _ _ nz

theorem digit_rate_table :
    [1,2,3,4,5,6,7,8,9].map digitRate = ([1,2,3,4,4,4,5,6,7]:List ℝ).map (·/8) := by
  norm_num [digitRate,endings,pairRate]

#print axioms Emirp.Orientation.digit_block_limit
#print axioms Emirp.Orientation.digit_prime_fraction
#print axioms Emirp.Orientation.digit_rate_table

end Emirp.Orientation
