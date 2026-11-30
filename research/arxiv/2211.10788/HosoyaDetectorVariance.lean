import HosoyaDetectorLocalMass
import HosoyaDetectorSampling

/-! A finite mean-square estimate on any translated interval of candidate values. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Finset PrimeObstruction
open scoped Classical
noncomputable section

private def bit {α : Type*} [DecidableEq α] (s : Finset α) (x : α) : ℝ := if x∈s then 1 else 0

private theorem bit_total {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    ∑ x, bit s x = s.card := by simp [bit]

private theorem centered_total {p : ℕ} [NeZero p] :
    ∑ x, (bit (localSet p) x-localMean p)=0 := by
  rw [sum_sub_distrib,bit_total,sum_const,card_univ,ZMod.card,nsmul_eq_mul,localMean]
  field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast (NeZero.ne p)]
  ring

private theorem centered_energy {p : ℕ} [NeZero p] :
    ∑ x, (bit (localSet p) x-localMean p)^2 = p*(localMean p*(1-localMean p)) := by
  have id (x : ZMod p) : (bit (localSet p) x-localMean p)^2 =
      (1-2*localMean p)*bit (localSet p) x + (localMean p)^2 := by
    unfold bit
    split_ifs <;> ring
  simp_rw [id]
  rw [sum_add_distrib,←mul_sum,bit_total,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have scale : (p:ℝ)*localMean p=(localSet p).card := by rw [localMean]; field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast (NeZero.ne p)]
  rw [←scale];ring

def meanHits (Q : ℕ) : ℝ := ∑ i : tests Q,
  letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primesLE (mem_filter.mp i.property).1⟩
  localMean i.val

theorem hits_variance (Q X A : ℕ) :
    ∑ n ∈ range X, ((hits Q (A+n):ℝ)-meanHits Q)^2 ≤
      2*((X:ℝ)+2*((2*Q)^2:ℕ)*harmonic ((2*Q)^2)) * (tests Q).card / 4 := by
  let q (i : tests Q) := i.val
  let (i : tests Q) : Fact (q i).Prime := ⟨Nat.prime_of_mem_primesLE (mem_filter.mp i.property).1⟩
  let μ (i : tests Q) := localMean (q i)
  let v (i : tests Q) (x : ZMod (q i)) := bit (localSet (q i)) x-μ i
  have cop : Pairwise (fun i j => (q i).Coprime (q j)) := by
    intro i j ne
    exact (Nat.coprime_primes (Fact.out (p:=(q i).Prime)) (Fact.out (p:=(q j).Prime))).mpr (fun h => ne (Subtype.ext h))
  have bound (i : tests Q) : q i ≤ 2*Q := (Nat.mem_primesLE.mp (mem_filter.mp i.property).1).1
  have moment := sample_variance q cop v (fun i => μ i*(1-μ i)) (fun _ => centered_total)
    (fun _ => centered_energy) (2*Q) X A bound
  have total (y : ℕ) : ∑ i, v i (y:ZMod (q i)) = (hits Q y:ℝ)-meanHits Q := by
    dsimp only [v]
    rw [sum_sub_distrib]
    congr 1
    have ids (i : tests Q) : bit (localSet (q i)) (y:ZMod (q i)) =
        if i.val∈pellDetectingPrimes y then (1:ℝ) else 0 := by
      simp only [bit,mem_localSet,q]
    simp_rw [ids]
    rw [sum_coe_sort (tests Q) (fun p : ℕ => if p∈pellDetectingPrimes y then (1:ℝ) else 0)]
    simp [hits]
  simp only [total] at moment
  have var : (∑ i, μ i*(1-μ i)) ≤ ((tests Q).card:ℝ)/4 := by
    calc
      _ ≤ ∑ _i : tests Q, (1/4:ℝ) := sum_le_sum (fun i _ => by nlinarith [sq_nonneg (μ i-1/2)])
      _ = _ := by simp; ring
  have harm : 0 ≤ (harmonic ((2*Q)^2):ℝ) := by
    have h : 0 ≤ harmonic ((2*Q)^2) := Finset.sum_nonneg (by intros; positivity)
    exact_mod_cast h
  exact moment.trans ((mul_le_mul_of_nonneg_left var (by positivity)).trans_eq (by ring))

#print axioms hits_variance
end
end Arxiv.«2211.10788».HosoyaDetectorSieve
