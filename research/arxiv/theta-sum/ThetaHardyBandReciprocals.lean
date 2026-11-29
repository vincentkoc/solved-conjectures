import ThetaHardyBandDiagonal
import ThetaPrimeProgressions

/-! Select the starting point of every band so all moving exceptional primes have finite reciprocal mass. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardyBandReciprocals
open ThetaHardyBandDiagonal ThetaPrimeProgressions

private lemma nonneg (P : ℕ → Prop) (n : ℕ) : 0≤primeRecip P n := by
  classical unfold primeRecip;split_ifs <;> positivity

theorem schedule (P : ℕ → ℕ → Prop) (sums : ∀ k,Summable (primeRecip (P k))) (floor : ℕ → ℕ) :
    ∃ N : ℕ → ℕ,(∀ k,floor k≤N k) ∧
      ∀ w : ℕ → ℕ,(∀ n,w n≠0 → N (w n)≤n) → Summable (primeRecip (diagonal w P)) := by
  classical
  have small (k : ℕ) : ∀ᶠ m : ℕ in atTop,(∑' j,primeRecip (P k) (j+m))<(1/2:ℝ)^k :=
    (tendsto_sum_nat_add (primeRecip (P k))).eventually (gt_mem_nhds (by positivity))
  have existsN (k : ℕ) : ∃ m : ℕ,floor k≤ m ∧ (∑' j,primeRecip (P k) (j+m))≤(1/2:ℝ)^k := by
    obtain ⟨m,lo,hi⟩ := ((eventually_ge_atTop (floor k)).and (small k)).exists
    exact ⟨m,lo,hi.le⟩
  choose N floorN tiny using existsN
  refine ⟨N,floorN,?_⟩
  intro w active
  let f (z : ℕ × ℕ) := primeRecip (P z.1) (z.2+N z.1)
  have sf : Summable f := by
    apply (summable_prod_of_nonneg (f:=f) (fun _ => nonneg _ _)).mpr
    constructor
    · intro k
      exact (sums k).comp_injective (add_left_injective (N k))
    · change Summable (fun k => ∑' j,primeRecip (P k) (j+N k))
      have geom : Summable (fun k : ℕ => (1/2:ℝ)^k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun j => nonneg (P k) (j+N k))) tiny geom
  let key (n : ℕ) : ℕ × ℕ := (w n,if w n=0 then n else n-N (w n))
  have inject : Function.Injective key := by
    intro m n h
    have e : w m=w n := congrArg Prod.fst h
    have q := congrArg Prod.snd h
    change (if w m=0 then m else m-N (w m))=(if w n=0 then n else n-N (w n)) at q
    rw [e] at q
    by_cases z : w n=0
    · simpa [z] using q
    simp only [if_neg z] at q
    have am := active m (by rwa [e])
    have an := active n z
    rw [e] at am
    omega
  apply Summable.of_nonneg_of_le (fun n => nonneg _ n) _ (sf.comp_injective inject)
  intro n
  change primeRecip (diagonal w P) n≤f (key n)
  by_cases d : n.Prime ∧ diagonal w P n
  · obtain ⟨pr,act,mem⟩ := d
    have eq : n-N (w n)+N (w n)=n := Nat.sub_add_cancel (active n act)
    change primeRecip (diagonal w P) n≤primeRecip (P (w n)) ((if w n=0 then n else n-N (w n))+N (w n))
    rw [if_neg act,eq]
    simp [primeRecip,diagonal,pr,mem,act]
  · have z : primeRecip (diagonal w P) n=0 := by simp [primeRecip,d]
    rw [z]
    exact nonneg _ _

end Arxiv.«2501.03234».ThetaHardyBandReciprocals
#print axioms Arxiv.«2501.03234».ThetaHardyBandReciprocals.schedule
