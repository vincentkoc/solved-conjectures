import ThetaReciprocalTupleLcm

/-! Rational reciprocal energy via the divisors of the common denominator. Karatsuba's
classical bound has an explicit logarithmic loss (Bourgain--Garaev, Lemma 4). -/
namespace Arxiv.«2501.03234».ThetaReciprocalTupleEnergy
open Finset ThetaReciprocalTupleLcm ThetaHorizontalBlockMoment
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def tuples (s : Finset ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun _ => s
def relations (s : Finset ℕ) (σ : ι → ℤ) := (tuples s).filter fun f => ∑ i,(σ i:ℚ)/(f i:ℚ)=0

theorem card {N k : ℕ} (hk : Fintype.card ι=2*k) {s : Finset ℕ} (hs : s⊆Ioc 0 N)
    {σ : ι → ℤ} (hσ : ∀ i,σ i=1 ∨ σ i = -1) :
    (relations s σ).card ≤ (divisorMax (N^k))^(2*k)*N^k := by
  let E := relations s σ
  have bounds (f : ι → ℕ) (hf : f∈E) (i : ι) : 0<f i ∧ f i≤N :=
    mem_Ioc.mp (hs (Fintype.mem_piFinset.mp (mem_filter.mp hf).1 i))
  have hl (f : ι → ℕ) (hf : f∈E) : level f∈Icc 1 (N^k) := by
    have hp := fun i => (bounds f hf i).1
    have H := square_dvd hp hσ (mem_filter.mp hf).2
    have H' := Nat.le_of_dvd (Finset.prod_pos fun i _ => hp i) H
    have hu : (∏ i,f i)≤N^(2*k) := by
      apply (Finset.prod_le_prod' (fun i _ => (bounds f hf i).2)).trans_eq
      simp [hk]
    have hlp : 0<level f := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun i _ => (hp i).ne'))
    apply mem_Icc.mpr
    refine ⟨hlp,?_⟩
    have hh := H'.trans hu
    rw [mul_comm 2 k,pow_mul] at hh
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hh
  have H := card_le_mul_card_image_of_maps_to (s:=E) (f:=level) hl ((divisorMax (N^k))^(2*k))
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at H
  apply H
  intro q hq
  have hsub : E.filter (fun f => level f=q)⊆tuples (q.divisors) := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [←(mem_filter.mp hf).2]
    exact Nat.mem_divisors.mpr ⟨dvd_lcm (mem_univ i),Nat.ne_of_gt (by
      rw [(mem_filter.mp hf).2];exact (mem_Icc.mp hq).1)⟩
  apply (card_le_card hsub).trans
  have ht : (tuples q.divisors:Finset (ι → ℕ)).card=q.divisors.card^(2*k) := by
    simp [tuples,Fintype.card_piFinset,hk]
  rw [ht]
  apply Nat.pow_le_pow_left
  unfold divisorMax
  apply le_sup (f:=fun t : ℕ => t.divisors.card) (b:=q)
  have hq' : q≤N^k := (mem_Icc.mp hq).2
  have hu : N^k≤(N^k)^4 := Nat.le_self_pow (by decide) _
  exact mem_range.mpr (Nat.lt_succ_of_le (hq'.trans hu))

#print axioms card
end
end Arxiv.«2501.03234».ThetaReciprocalTupleEnergy
