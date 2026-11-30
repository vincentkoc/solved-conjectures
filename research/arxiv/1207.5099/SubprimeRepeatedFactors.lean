import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # The mean contribution of repeated prime factors -/

namespace Arxiv.«1207.5099».RayFixedPoints
open Finset ArithmeticFunction

/-- Positive square roots of square divisors of a positive integer. -/
def roots (n : ℕ) : Finset ℕ := n.divisors.filter (fun d ↦ d*d ∣ n)

private theorem mem_roots {d n : ℕ} (hn : n≠0) : d ∈ roots n ↔ d*d ∣ n := by
  simp only [roots,mem_filter,Nat.mem_divisors]
  exact ⟨fun h ↦ h.2,fun h ↦ ⟨⟨(dvd_mul_right d d).trans h,hn⟩,h⟩⟩

private theorem roots_grow {p m : ℕ} (pp : p.Prime) (mp : 0<m) :
    (roots m).card+1 ≤ (roots (p*p*m)).card := by
  let n := p*p*m
  have np : 0<n := Nat.mul_pos (Nat.mul_pos pp.pos pp.pos) mp
  let f (d : ℕ) := p*d
  have incl : (roots m).image f ⊆ (roots n).erase 1 := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    have root := (mem_roots mp.ne').mp hd
    have dp : 0<d := by
      by_contra! no
      have eq : d=0 := by omega
      simp [eq,mp.ne'] at root
    have large : 1 < f d := (pp.one_lt).trans_le (Nat.le_mul_of_pos_right _ dp)
    apply mem_erase.mpr
    refine ⟨large.ne', (mem_roots np.ne').mpr ?_⟩
    have h := Nat.mul_dvd_mul_left (p*p) root
    simpa [f,n,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have inj : Function.Injective f := fun _ _ eq ↦ Nat.eq_of_mul_eq_mul_left pp.pos eq
  have bound := card_le_card incl
  rw [card_image_of_injective _ inj,card_erase_of_mem (s:=roots n)
    ((mem_roots np.ne').mpr (by simp))] at bound
  have pos := Finset.card_pos.mpr (show (roots n).Nonempty from ⟨1,(mem_roots np.ne').mpr (by simp)⟩)
  change _ ≤ (roots n).card
  omega

theorem total_factors_le {n : ℕ} (hn : 0<n) :
    n.primeFactorsList.length ≤ n.primeFactors.card+2*(roots n).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sf : Squarefree n
    · have eq : n.primeFactors.card=n.primeFactorsList.length := by
        rw [←Nat.toFinset_factors,List.toFinset_card_of_nodup sf.nodup_primeFactorsList]
      omega
    · rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p,pp,m,eq⟩ := sf
      have mp : 0<m := by
        apply Nat.pos_of_ne_zero
        intro z
        simp [eq,z] at hn
      have down : m<n := by
        rw [eq]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
          (show 1<p*p by have h := Nat.mul_le_mul pp.two_le pp.two_le; omega) mp
      have old := ih m down mp
      have mono := Finset.card_le_card (Nat.primeFactors_mono
        (show m∣n by rw [eq]; exact dvd_mul_left ..) hn.ne')
      have more := roots_grow pp mp
      have changeCount : n.primeFactorsList.length=2+m.primeFactorsList.length := by
        change cardFactors n=2+cardFactors m
        rw [eq,cardFactors_mul (Nat.mul_ne_zero pp.ne_zero pp.ne_zero) mp.ne',
            cardFactors_mul pp.ne_zero pp.ne_zero,cardFactors_apply_prime pp]
      rw [←eq] at more
      omega

theorem roots_mean (X : ℕ) :
    (∑ i ∈ range X, ((roots (i+1)).card:ℝ)) ≤
      (X:ℝ)*(∑' d : ℕ, ((d:ℝ)^2)⁻¹) := by
  classical
  have id (i : ℕ) (hi : i∈range X) :
      roots (i+1) = (range (X+1)).filter (fun d ↦ d*d ∣ i+1) := by
    ext d
    rw [mem_roots (by omega),mem_filter]
    constructor
    · intro h
      have le := Nat.le_of_dvd (Nat.zero_lt_succ _) ((dvd_mul_right d d).trans h)
      exact ⟨mem_range.mpr (by have := mem_range.mp hi; omega),h⟩
    · exact And.right
  have row (i : ℕ) (hi : i∈range X) : ((roots (i+1)).card:ℝ) =
      ∑ d ∈ range (X+1), (if d*d ∣ i+1 then (1:ℝ) else 0) := by
    rw [id i hi]; simp
  rw [sum_congr rfl row,sum_comm]
  have cell (d : ℕ) : (∑ i ∈ range X, if d*d ∣ i+1 then (1:ℝ) else 0) ≤
      X*((d:ℝ)^2)⁻¹ := by
    rw [sum_boole,Nat.card_multiples]
    simpa [sq,div_eq_mul_inv] using (Nat.cast_div_le (n:=d*d) (m:=X) (α:=ℝ))
  calc
    _ ≤ ∑ d ∈ range (X+1), (X:ℝ)*((d:ℝ)^2)⁻¹ := sum_le_sum (fun d _ ↦ cell d)
    _ = (X:ℝ)*∑ d ∈ range (X+1), ((d:ℝ)^2)⁻¹ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.summable_nat_pow_inv.mpr (by decide : 1<2)).sum_le_tsum _ (fun d _ ↦ by positivity))
      (Nat.cast_nonneg _)

end Arxiv.«1207.5099».RayFixedPoints

#print axioms Arxiv.«1207.5099».RayFixedPoints.total_factors_le
#print axioms Arxiv.«1207.5099».RayFixedPoints.roots_mean
