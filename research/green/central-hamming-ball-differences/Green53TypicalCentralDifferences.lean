import Green53SimultaneousShiftWitnesses
import Green53ExponentialLayoutFailures
import Green53CentralRadiusParameters

/-! # Typical ordered bases realize every difference at the last possible radius -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

def rich_differences {K n : ℕ} (bases : Fin K → Frame n) : Prop :=
  ∀ centres : Fin K → Cube n, ∀ y : Cube n, 2^(n/4) ≤
    (witnesses bases (fun i => bases i (centres i)) y (n/2-1)).card

theorem typical_difference_counts (K n s : ℕ) (Q : ℕ) (scale : Q=hole_scale (4*K+2) (4*s+3))
    (large : 2*(4*K+3)*(Q*Q)≤n) (num : 64≤n) (logsize : 16*(K+1)≤2^s)
    (coef : K^2+K+1≤2^(n/16)) :
    (univ.filter fun bases : Fin K → Frame n => ¬rich_differences bases).card * 2^(n/8) ≤
      Fintype.card (Fin K → Frame n) := by
  classical
  obtain ⟨r,t,D,cap,rn,short,rank,room,budget⟩ := central_parameters K n s Q scale large num
  have bound := layout_failure_rate K n D r s num logsize short cap rn coef
  apply le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) bound
  intro b hb
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun clean => (mem_filter.mp hb).2 ?_⟩
  intro centres y
  have cnt := shift_witnesses b (fun i => b i (centres i)) y clean (by omega : n/2-1<n/2) rank budget
  have exp := (Nat.pow_le_pow_right (by decide : 0<2) room).trans cnt
  rw [pow_succ] at exp
  omega

theorem eventually_rich (K : ℕ) : ∀ᶠ n : ℕ in Filter.atTop,
    (univ.filter fun bases : Fin K → Frame n => ¬rich_differences bases).card * 2^(n/8) ≤
      Fintype.card (Fin K → Frame n) := by
  let s := 16*(K+1)
  let Q := hole_scale (4*K+2) (4*s+3)
  refine Filter.eventually_atTop.mpr ⟨64+2*(4*K+3)*(Q*Q)+16*(K^2+K+1),?_⟩
  intro n hn
  have big := Nat.lt_two_pow_self (n:=s)
  have pow := Nat.lt_two_pow_self (n:=n/16)
  exact typical_difference_counts K n s Q rfl (by omega) (by omega) big.le (by omega)

end Green53PairedComplements

#print axioms Green53PairedComplements.rich_differences
#print axioms Green53PairedComplements.typical_difference_counts
#print axioms Green53PairedComplements.eventually_rich
