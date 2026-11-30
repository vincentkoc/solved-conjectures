import ThetaHardyRelativeNormalization
import ThetaHardyUniformPrimeMoment

/-! Sieve bound for a hyperbola with a cutoff chosen from a finite family at each prime. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardySparseCutoffSieve
open ThetaHardyUniformCutoffMoment (tail keep)
open ThetaRowCorrelations (low row denominatorWeight)

lemma extend {T H N : ℕ} (h : H≤N) (p : ℕ) : tail T H p=
    low N (fun d => H/d) (fun d => if T<d then (if d≤H then 1 else 0) else 0) p := by
  unfold tail low
  let f (d : ℕ) := ((if T<d then (if d≤H then (1:ℝ) else 0) else 0)/d)*row d (H/d) p
  calc
    _ = ∑ d∈Icc 2 H,f d := sum_congr rfl (fun d m => by
      have dh := (mem_Icc.mp m).2
      simp only [f,keep,if_pos dh])
    _ = ∑ d∈Icc 2 N,f d := sum_subset (fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans h⟩)
      (fun d m no => by
        have big : ¬d≤H := fun val => no (mem_Icc.mpr ⟨(mem_Icc.mp m).1,val⟩)
        simp [f,big])

theorem original : ∃ C : ℝ,0≤C ∧ ∀ {N T : ℕ},2≤N → 0<T → ∀ (s h : Finset ℕ) (H : ℕ → ℕ),
    (∀ p∈s,p.Prime ∧ N<p ∧ p≤N^64) → (∀ j∈h,j≤N) → (∀ p∈s,H p∈h) →
    (∑ p∈s,(tail T (H p) p)^2)≤(h.card:ℝ)*C*(1/denominatorWeight T)^2*((N:ℝ)^64/log N) := by
  classical
  obtain ⟨C,c,est⟩ := ThetaSievedWindows.tail_prime_band
  refine ⟨C,c,?_⟩
  intro N T npos tpos s h H primes bounded many
  have cell (j : ℕ) (m : j∈h) : (∑ p∈s,(tail T j p)^2)≤C*(1/denominatorWeight T)^2*(N:ℝ)^64/log N := by
    have A := est N T npos tpos (fun d => j/d) (fun d : ℕ => if d≤j then (1:ℝ) else 0) 1
      (by norm_num) (by intro d _;split_ifs <;> norm_num) s primes
    simpa only [extend (T:=T) (bounded j m)] using A
  have point (p : ℕ) (m : p∈s) : (tail T (H p) p)^2≤∑ j∈h,(tail T j p)^2 :=
    single_le_sum (fun j _ => sq_nonneg (tail T j p)) (many p m)
  apply (sum_le_sum point).trans
  rw [sum_comm]
  apply (sum_le_sum cell).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

end Arxiv.«2501.03234».ThetaHardySparseCutoffSieve
#print axioms Arxiv.«2501.03234».ThetaHardySparseCutoffSieve.original
