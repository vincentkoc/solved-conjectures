import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! A positive universal lower bound for products of odd-prime marginal weights. -/
namespace Arxiv.«2501.03234».ThetaTernaryMarginalProduct
open Finset
noncomputable section

def cost (i : ℕ) : ℝ := 1/(4*(i:ℝ)^2+6*i+3)
private def v (i : ℕ) : ℝ := 1/(4*(i:ℝ))
private theorem cost_pos (i : ℕ) : 0<cost i := by unfold cost;positivity
private theorem cost_le (i : ℕ) (hi : 0 < i) : cost i≤v i-v (i+1) := by
  simp only [cost,v,Nat.cast_add,Nat.cast_one]
  have hi₀ : 0<(i:ℝ) := Nat.cast_pos.mpr hi
  field_simp
  nlinarith only [Nat.cast_nonneg (α:=ℝ) i,sq_nonneg (i:ℝ)]

private theorem tail_sum (N : ℕ) : ∑ i∈range N,cost (i+1)≤v 1-v (N+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih,cost_le (n+1) (Nat.succ_pos _)]

private theorem sum_tail (s : Finset ℕ) (hs : 0∉s) : ∑ i∈s,cost i≤1/4 := by
  let N := s.sup id+1
  have hsub : s⊆(range N).image (·+1) := by
    intro i hi
    have hpos : 0 < i := Nat.pos_of_ne_zero (fun h => hs (h ▸ hi))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact mem_image.mpr ⟨j,mem_range.mpr (by have hh : j+1≤s.sup id := le_sup (f:=id) hi;dsimp [N];omega),rfl⟩
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (cost_pos i).le)
  rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)] at hle
  have hv : 0≤v (N+1) := by unfold v;positivity
  have h1 : v 1=(1:ℝ)/4 := by norm_num [v]
  linarith only [hle,tail_sum N,hv,h1]

private theorem product_ge (s : Finset ℕ) : 1-∑ i∈s,cost i≤∏ i∈s,(1-cost i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have h : 0≤1-cost a := by
      unfold cost
      have hh : 1≤4*(a:ℝ)^2+6*a+3 := by nlinarith [sq_nonneg (a:ℝ),Nat.cast_nonneg (α:=ℝ) a]
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hh,show (1:ℝ)/1=1 by norm_num]
    have hp := mul_nonneg (cost_pos a).le (sum_nonneg (s:=s) (f:=cost) (fun i _ => (cost_pos i).le))
    exact (by linarith only [hp] : 1-(cost a+∑ i∈s,cost i)≤(1-cost a)*(1-∑ i∈s,cost i)).trans
      (mul_le_mul_of_nonneg_left ih h)

theorem uniform (s : Finset ℕ) : 1/2≤∏ i∈s,(1-cost i) := by
  by_cases hs : 0∈s
  · rw [←insert_erase hs,prod_insert (notMem_erase 0 s)]
    have h := (product_ge (s.erase 0)).trans' (by linarith only [sum_tail (s.erase 0) (notMem_erase 0 s)] :
      (3:ℝ)/4≤1-∑ i∈s.erase 0,cost i)
    rw [show cost 0=(1:ℝ)/3 by norm_num [cost]]
    linarith only [h]
  · exact (by linarith only [sum_tail s hs] : (1:ℝ)/2≤1-∑ i∈s,cost i).trans (product_ge s)

def lowerWeight (p : ℕ) : ℝ := if p=2 then 1 else 1-1/((p:ℝ)^2-3*p+3)

theorem primes (s : Finset ℕ) (hs : ∀ p∈s,p.Prime) : 1/2≤∏ p∈s,lowerWeight p := by
  let t := s.erase 2
  have ht (p : ℕ) (hp : p∈t) : Odd p ∧ 3≤p := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hp
    exact ⟨(hs p hm).odd_of_ne_two hne,by have hh := (hs p hm).two_le;omega⟩
  let idx := fun p : ℕ => (p-3)/2
  have hp' (p : ℕ) (hp : p∈t) : 2*idx p+3=p := by obtain ⟨⟨k,hk⟩,h₃⟩ := ht p hp;dsimp [idx];omega
  have hu := uniform (t.image idx)
  rw [prod_image (fun a ha b hb he => by have h₁ := hp' a ha;have h₂ := hp' b hb;omega)] at hu
  have he : ∏ p∈t,(1-cost (idx p))=∏ p∈t,lowerWeight p := by
    apply prod_congr rfl
    intro p hp
    have hh : (p:ℝ)=2*(idx p:ℝ)+3 := by exact_mod_cast (hp' p hp).symm
    rw [lowerWeight,if_neg (mem_erase.mp hp).1,cost,hh]
    ring_nf
  rw [he] at hu
  by_cases h₂ : 2∈s
  · rw [←prod_erase_mul _ lowerWeight h₂,show lowerWeight 2=1 by simp [lowerWeight],mul_one]
    exact hu
  · simpa [t,erase_eq_of_notMem h₂] using hu

#print axioms uniform
#print axioms primes
end
end Arxiv.«2501.03234».ThetaTernaryMarginalProduct
