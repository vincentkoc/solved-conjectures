import Green33SievePeriodic
import CunninghamPrimePeriodSupply

/-! Choose a finite set of splitting primes whose surviving proportion
of input residues is arbitrarily small. -/
namespace Green33OrderSieve
open Finset

private theorem totient_budget (S:Finset ℕ) (ok:∀ p∈S,eligible p) :
    ((period S).totient:ℝ)*(1+∑ p∈S,(p:ℝ)⁻¹)≤period S := by
  induction S using Finset.induction_on with
  | empty => simp [period]
  | @insert p S hp ih =>
    have prime: p.Prime := (ok p (mem_insert_self ..)).1
    have prev:∀ r∈S,eligible r := fun r h=>ok r (mem_insert_of_mem h)
    have base:=ih prev
    have cop:p.Coprime (period S) := Nat.coprime_prod_right_iff.mpr (fun r hr=>
      (Nat.coprime_primes prime (prev r hr).1).mpr (fun eq=>hp (eq ▸ hr)))
    have prd:period (insert p S)=p*period S := by simp [period,hp]
    rw [prd,Nat.totient_mul cop,Nat.totient_prime prime,sum_insert hp,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub prime.one_le,Nat.cast_one]
    have pp:(0:ℝ)<p := by exact_mod_cast prime.pos
    have pm:(1:ℝ)≤p := by exact_mod_cast prime.one_le
    have tn:(0:ℝ)≤(period S).totient := Nat.cast_nonneg _
    have cap:((period S).totient:ℝ)≤period S := by exact_mod_cast Nat.totient_le (period S)
    have x:=mul_le_mul_of_nonneg_left base (sub_nonneg.mpr pm)
    have scale:((p:ℝ)-1)*(p:ℝ)⁻¹≤1 := by
      have e:=mul_le_mul_of_nonneg_right (show (p:ℝ)-1≤p by linarith) (inv_nonneg.mpr pp.le)
      simpa [pp.ne'] using e
    have y:=mul_le_mul_of_nonneg_right scale tn
    nlinarith only [x,y,cap]

/-- The reduced residue proportion for a finite product of primes in the
single splitting progression 1 modulo 840 tends arbitrarily close to zero. -/
theorem sparse_period {δ:ℝ} (pos:0<δ) :
    ∃ S:Finset ℕ,(∀ p∈S,eligible p) ∧ ((period S).totient:ℝ)≤δ*period S := by
  classical
  let f (p:ℕ):ℝ:=if p.Prime ∧ (p:ZMod 840)=1 then (p:ℝ)⁻¹ else 0
  have ns:¬Summable f := CunninghamChain.PrimePeriodSupply.progression_reciprocals (1:ZMod 840) isUnit_one
  have large:∃ T:Finset ℕ,δ⁻¹<∑ p∈T,f p := by
    by_contra! cap
    apply ns
    apply summable_of_sum_le (c:=δ⁻¹) _ cap
    intro p
    dsimp only [f];split <;> positivity
  obtain ⟨T,high⟩:=large
  let S:Finset ℕ:=T.filter (fun (p:ℕ)=>p.Prime ∧ (p:ZMod 840)=1)
  have ok (p:ℕ) (hp:p∈S):eligible p := by
    obtain ⟨_,pr,modulus⟩:=mem_filter.mp hp
    exact ⟨pr,(ZMod.natCast_eq_natCast_iff p 1 840).mp (by simpa using modulus)⟩
  have sum_eq:(∑ p∈S,(p:ℝ)⁻¹)=∑ p∈T,f p := by simp [S,f,sum_filter]
  have budget:=totient_budget S ok
  rw [sum_eq] at budget
  have large':δ⁻¹≤1+∑ p∈T,f p := by linarith
  have bound:((period S).totient:ℝ)*δ⁻¹≤period S :=
    (mul_le_mul_of_nonneg_left large' (Nat.cast_nonneg _)).trans budget
  rw [←div_eq_mul_inv,div_le_iff₀ pos,mul_comm] at bound
  exact ⟨S,ok,bound⟩

#print axioms sparse_period
end Green33OrderSieve
