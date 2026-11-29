import Green53TypicalExactCapTests
import Green53CentralDifferenceErasures

/-! # The precise sumset after arbitrary further erasures -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

def erased_uncovered {K n : ℕ} (b : Fin K → Frame n) (c : Fin K → Cube n) (R : ℕ)
    (T : Finset (Cube n)) : Set (Cube n) := uncovered b c R \ (T : Set (Cube n))

theorem exact_sumset {K n : ℕ} {b : Fin K → Frame n} (good : exact_caps b)
    (c : Fin K → Cube n) (R : ℕ) (rad : R≤n/2+n/cap_scale K) (T : Finset (Cube n))
    (small : 2*T.card<2^(n/4)) (y : Cube n) :
    y ∈ erased_uncovered b c R T + erased_uncovered b c R T ↔
    ∀ i,2*(R+1)≤n+(zeros (b i y)).card := by
  classical
  let A := witnesses b (fun i => b i (c i)) y R
  have test := good R rad (fun i => b i (c i)) y
  constructor
  · rintro ⟨x,hx,z,hz,eqn⟩
    change x+z=y at eqn
    have ident : x+y=z := by rw [←eqn,←add_assoc,ZModModule.add_self,zero_add]
    apply test.1.mp
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,fun i => ⟨hx.1 i,ident ▸ hz.1 i⟩⟩⟩
  · intro feasible
    have num : 2^(n/4)≤A.card := test.2.1 (test.1.mpr feasible)
    have cnt := erase_two_endpoints A T y
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(A.filter fun x => x∉T ∧ x+y∉T).card by omega)
    obtain ⟨original,left,right⟩ := mem_filter.mp hx
    have terms := (mem_filter.mp original).2
    exact ⟨x,⟨fun i => (terms i).1,left⟩,x+y,⟨fun i => (terms i).2,right⟩,
      by change x+(x+y)=y; rw [←add_assoc,ZModModule.add_self,zero_add]⟩

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.erased_uncovered
#print axioms Green53ExactMedianCaps.exact_sumset
