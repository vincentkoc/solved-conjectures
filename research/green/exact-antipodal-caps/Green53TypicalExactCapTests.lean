import Green53JointCapWitnesses
import Green53LinearCapParameters
import Green53ExponentialLayoutFailures

/-! # The simultaneous cap criterion through a linear interval of radii -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

def cap_scale (K : ℕ) := hole_scale (4*K+2) (4*(16*(K+1))+3)

def exact_caps {K n : ℕ} (b : Fin K → Frame n) : Prop :=
  ∀ R≤n/2+n/cap_scale K, ∀ c : Fin K → Cube n, ∀ y : Cube n,
    ((witnesses b c y R).Nonempty ↔ ∀ i,2*(R+1)≤n+(zeros (b i y)).card) ∧
    ((witnesses b c y R).Nonempty → 2^(n/4)≤(witnesses b c y R).card) ∧
    (∀ i j,n+(zeros (b i y)).card<2*(R+1) → n+(zeros (b j y)).card<2*(R+1) → i=j)

theorem typical_caps (K : ℕ) : ∀ᶠ n : ℕ in Filter.atTop,
    (univ.filter fun b : Fin K → Frame n => ¬exact_caps b).card * 2^(n/8) ≤
      Fintype.card (Fin K → Frame n) := by
  classical
  let s := 16*(K+1)
  let Q := cap_scale K
  refine Filter.eventually_atTop.mpr ⟨64+2*(4*K+3)*(Q*Q)+16*(K^2+K+1),?_⟩
  intro n hn
  have num : 64≤n := by omega
  have coef : K^2+K+1≤2^(n/16) := by have := Nat.lt_two_pow_self (n:=n/16); omega
  obtain ⟨r,t,D,depth,cap,rn,short,rank,room,budget⟩ :=
    cap_parameters K n s (n/2+n/Q) Q rfl (by omega) num (by omega)
  have bound := layout_failure_rate K n D r s num ((Nat.lt_two_pow_self (n:=s)).le) short cap rn coef
  apply le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) bound
  intro b hb
  refine mem_filter.mpr ⟨mem_univ _,fun clean => (mem_filter.mp hb).2 ?_⟩
  intro R rad c y
  have feasible (hy : ∀ i,2*(R+1)≤n+(zeros (b i y)).card) :
      2^(n/4)≤(witnesses b c y R).card := by
    have more := Nat.choose_le_choose t (show n-(n/2+n/Q)≤n-R by change R≤n/2+n/Q at rad; omega)
    have cnt := cap_witnesses b c y clean hy rank (budget.trans_le (Nat.mul_le_mul_right _ more))
    have exp := (Nat.pow_le_pow_right (by decide : 0<2) room).trans cnt
    rw [pow_succ] at exp
    omega
  refine ⟨⟨necessary_capacity b c y,fun h => card_pos.mp ((Nat.two_pow_pos _).trans_le (feasible h))⟩,
    fun h => feasible (necessary_capacity b c y h),?_⟩
  intro i j hi hj
  by_contra ne
  apply clean.2
  change R≤n/2+n/Q at rad
  exact mem_filter.mpr ⟨mem_univ _,i,j,ne,y,mem_filter.mpr ⟨mem_univ _,by change (zeros (b i y)).card<r; omega⟩,
    mem_filter.mpr ⟨mem_univ _,by change (zeros (b j y)).card<r; omega⟩⟩

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.cap_scale
#print axioms Green53ExactMedianCaps.exact_caps
#print axioms Green53ExactMedianCaps.typical_caps
