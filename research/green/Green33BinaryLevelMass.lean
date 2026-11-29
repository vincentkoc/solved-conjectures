import Green33BinaryLocalizedCounts
import Green33FifthMarginTolerance

/-! A global squared level error gives accurate upper-level counts in
every coset once the first moment there is known. -/
namespace Green33EvenOrderDefect
open Finset Green33CrossDilation
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [DecidableEq K]

theorem level_mass_in_cell (f:G→ℕ) (r:ℕ) (U:Finset G) (k Q T:ℝ) (tp:0<T)
    (big:10^36≤k) (size:k^2=2*Q+1) (volume:T*U.card=Q)
    (mass:|(∑ z∈U,(f z:ℝ))-2*Q/T|≤Q/10^8)
    (err:(∑ z:G,((f z:ℝ)-r-3*indicator f r z)^2)≤480*k) :
    |(∑ z∈U,indicator f r z)-density r*(U.card:ℝ)|≤Q/10^6:=by
  have deviation:=(local_level_error f r U).trans err
  have eq:Q/T=U.card:=(div_eq_iff tp.ne').mpr (by linarith only [volume])
  rw [mul_div_assoc,eq] at mass
  obtain ⟨a,b⟩:=abs_le.mp mass
  obtain ⟨c,d⟩:=abs_le.mp deviation
  have grow:=mul_nonneg (show 0≤k by linarith) (sub_nonneg.mpr big)
  unfold density
  apply abs_le.mpr;constructor <;> linarith only [a,b,c,d,grow,big,size]

theorem shift_in_cell (π:G→+K) (w:K) (s:G) (valid:π s=0) (h:G→ℝ):
    (∑ z∈groupFiber π w,h (z-s))=∑ z∈groupFiber π w,h z:=by
  have eq:=translated (fun z=>if π z=w then h z else 0) (-s)
  simpa only [groupFiber,map_add,map_neg,valid,neg_zero,add_zero,sub_eq_add_neg,←sum_filter] using eq

#print axioms level_mass_in_cell
#print axioms shift_in_cell
end Green33EvenOrderDefect
