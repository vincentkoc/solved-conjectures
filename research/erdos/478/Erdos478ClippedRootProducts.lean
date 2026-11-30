import Erdos478TrimmedMomentFrontier
import Erdos478ConditionedGapWealth

/-! Conditional Laplace control of a capped collision count on a schedule of
prime gap lengths, after any solvable group observation. -/
namespace Erdos478.TrimmedGaps
open Polynomial Finset BinaryGap FirstCollision FrobeniusCounts StoppedGaps SolvableConditioning
open scoped Classical
noncomputable section

def clippedSum (s : ℕ) (x : History) (n : ℕ) := ∑ i∈range n,clipped s (x i)

theorem clippedSum_congr {s n : ℕ} {x y : History} (eq : ∀ i<n,x i=y i) :
    clippedSum s x n=clippedSum s y n := sum_congr rfl fun i hi => congrArg (clipped s) (eq i (mem_range.mp hi))

theorem coset_laplace {G Y : Type*} [Group G] [Fintype G] [Fintype Y] [Nontrivial Y]
    [MulAction G Y] (N : Subgroup G) [Fintype N]
    (pairs : ∀ a b c d : Y,(a=b ↔ c=d) → ∃ n : N,n.val • a=c ∧ n.val • b=d)
    (w : G → ℝ) (wn : ∀ g,0≤w g) (stable : ∀ (n : N) g,w (n.val*g)=w g)
    {s : ℕ} (hs : 0<s) {θ : ℝ} (ht : 0≤θ) :
    uniform G (fun g => w g*Real.exp (-θ*clipped s (fixedCount Y g)))≤
      uniform G w*Real.exp (-θ*floorMean s+θ^2) := by
  let L := Real.exp (-θ*floorMean s+θ^2)
  have eq : uniform G (fun g => w g*L)=uniform G w*L := by
    have h : (fun g => w g*L)=L • w := by ext; simp [mul_comm]
    rw [h,map_smul,smul_eq_mul,mul_comm]
  rw [←eq,←coset_average N (fun g => w g*Real.exp _)]
  apply uniform_mono
  intro g
  simp_rw [stable]
  change uniform N (w g • (fun n : N => Real.exp (-θ*clipped s (fixedCount Y (n.val*g)))))≤_
  rw [map_smul,smul_eq_mul]
  obtain ⟨one,two⟩ := pair_coset_moments N pairs g
  exact mul_le_mul_of_nonneg_left (clipped_laplace _ one two hs ht) (wn g)

variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]
variable {B : Type*} [Group B] [Group.IsSolvable B]

theorem schedule_laplace (χ : Aut K →* B) (w : B → ℝ) (wn : ∀ b,0≤w b)
    (f : Schedule) (T : ℕ) (ord : ordered f T) (three : ∀ i<T,2<(f i).val)
    (obs : ∀ i<T,obstructed (f i).val)
    (split : ∀ i<T,((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    {s : ℕ} (hs : 0<s) {θ : ℝ} (ht : 0≤θ) (m : ℕ) (hm : m≤T) :
    uniform (Aut K) (fun g => w (χ g)*Real.exp (-θ*clippedSum s (fixedHistory K f g) m))≤
      uniform (Aut K) (fun g => w (χ g))*Real.exp ((-θ*floorMean s+θ^2)*m) := by
  induction m with
  | zero => simp [clippedSum]
  | succ n ih =>
    have hn : n<T := by omega
    let l := (f n).val
    let S := earlier f n
    have small (k : ℕ) (hk : k∈S) : 0<k ∧ k<l := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact ⟨(f i).prop.pos,ord i n (mem_range.mp hi) hn⟩
    have splits (k : ℕ) (hk : k∈insert l S) : ((rationalGap k).map (algebraMap ℚ K)).Splits := by
      rcases mem_insert.mp hk with rfl|h
      · exact split n hn
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact split i (lt_trans (mem_range.mp hi) hn)
    have card := gap_card K (f n).prop (split n hn)
    let : Nontrivial (GapRoots K l) := Fintype.one_lt_card_iff_nontrivial.mp
      (card.symm ▸ (f n).prop.one_lt)
    let N := conditionedKernel K S χ
    let C (g : Aut K) := w (χ g)*Real.exp (-θ*clippedSum s (fixedHistory K f g) n)
    have stable (u : N) (g : Aut K) : C (u.val*g)=C g := by
      dsimp only [C]
      rw [map_mul,show χ u.val=1 from u.property.2,one_mul]
      rw [clippedSum_congr (past_unchanged K f (⟨u.val,u.property.1⟩ : LowerKernel K S) g)]
    have step := coset_laplace N (solvable_lower_pairs K S (f n).prop (three n hn) (obs n hn) small splits χ)
      C (fun g => mul_nonneg (wn _) (Real.exp_pos _).le) stable hs ht
    calc
      _=uniform (Aut K) (fun g => C g*Real.exp (-θ*clipped s (fixedCount (GapRoots K l) g))) := by
        congr 1
        funext g
        simp only [clippedSum,sum_range_succ,mul_add,Real.exp_add,C,mul_assoc]
        rfl
      _≤_ := step.trans (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos _).le) |>.trans_eq (by
        rw [mul_assoc,←Real.exp_add,Nat.cast_succ,mul_add,mul_one])

theorem clipped_shortfall (χ : Aut K →* B) (w : B → ℝ) (wn : ∀ b,0≤w b)
    (f : Schedule) (T : ℕ) (ord : ordered f T) (three : ∀ i<T,2<(f i).val)
    (obs : ∀ i<T,obstructed (f i).val)
    (split : ∀ i<T,((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    {s : ℕ} (hs : 0<s) {a : ℝ} (ha : a≤floorMean s) :
    uniform (Aut K) (fun g => if clippedSum s (fixedHistory K f g) T≤a*T then w (χ g) else 0)≤
      uniform (Aut K) (fun g => w (χ g))*Real.exp (-((floorMean s-a)^2/4)*T) := by
  let θ := (floorMean s-a)/2
  have ht : 0≤θ := by dsimp [θ];linarith
  let q := Real.exp (-θ*(a*T))
  let F (g : Aut K) : ℝ := if clippedSum s (fixedHistory K f g) T≤a*T then w (χ g) else 0
  have major (g : Aut K) : (q • F) g ≤ w (χ g)*Real.exp (-θ*clippedSum s (fixedHistory K f g) T) := by
    simp only [Pi.smul_apply,smul_eq_mul,F]
    split_ifs with h
    · rw [mul_comm q]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht))) (wn _)
    · simp [mul_nonneg (wn _) (Real.exp_pos _).le]
  have h := (uniform_mono major).trans (schedule_laplace K χ w wn f T ord three obs split hs ht T le_rfl)
  rw [map_smul,smul_eq_mul] at h
  apply (le_of_mul_le_mul_left (a:=q) _ (Real.exp_pos _))
  apply h.trans_eq
  dsimp only [q,θ]
  rw [mul_left_comm,←Real.exp_add]
  congr 2
  ring

#print axioms coset_laplace
#print axioms schedule_laplace
#print axioms clipped_shortfall
end
end Erdos478.TrimmedGaps
