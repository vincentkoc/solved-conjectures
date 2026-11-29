import Green53ExtremalWeightProfiles
import Green53RealizedTypeSchedules

/-! # Exact extremal schedules on the same balanced partition -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts
open scoped Classical BigOperators
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {d : ℕ} {U V : Type*} [Fintype U] [Fintype V] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]

theorem bool_count (bs : List Bool) : bs.count true+bs.count false=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp <;> omega

theorem extremal_selections (E : MaskModel d U V) (r : ℕ) (hr : r≤d) :
    ∃ L R : Set V, (∃ v∈L,E.tag v=0) ∧ (∃ v∈R,E.tag v=0) ∧
      type_flags d E.tag L=List.replicate r false++List.replicate (d-r) true ∧
      type_flags d E.tag R=List.replicate (d-r) true++List.replicate r false ∧
      Nat.card (selected_doubles E.value R)=2^(∑ i∈Finset.range r,(d-r+1+i)) ∧
      ∀ Y, (∃ v∈Y,E.tag v=0) → (type_flags d E.tag Y).count false=r →
        ∀ g, spectrum_weight E.value L g ≤ spectrum_weight E.value Y g ∧
             spectrum_weight E.value Y g ≤ spectrum_weight E.value R g := by
  obtain ⟨L,l0,lf,_⟩ := basal_words E (List.replicate r false++List.replicate (d-r) true) (by simp <;> omega)
  obtain ⟨R,r0,rf,rc⟩ := basal_words E (List.replicate (d-r) true++List.replicate r false) (by simp <;> omega)
  refine ⟨L,R,l0,r0,lf,rf,rc.trans (sorted_largest ..),?_⟩
  intro Y y0 count g
  have cnt := bool_count (type_flags d E.tag Y)
  have len : (type_flags d E.tag Y).length=d := by simp [type_flags]
  have tr : (type_flags d E.tag Y).count true=d-r := by omega
  rw [E.law L (by simpa [seen] using l0),E.law Y (by simpa [seen] using y0),
    E.law R (by simpa [seen] using r0),lf,rf]
  simpa only [List.nil_append,List.append_nil,tr,count] using
    sorted_bounds 2 1 [] (type_flags d E.tag Y) [] g (by decide)

theorem strict_selection_exchange (E : MaskModel d U V) (Y Z : Set V)
    (y0 : ∃ v∈Y,E.tag v=0) (z0 : ∃ v∈Z,E.tag v=0) (front back : List Bool)
    (y : type_flags d E.tag Y=front++false::true::back) (z : type_flags d E.tag Z=front++true::false::back) :
    Nat.card (selected_doubles E.value Y)<Nat.card (selected_doubles E.value Z) := by
  rw [←weight_one,←weight_one,E.law Y (by simpa [seen] using y0),E.law Z (by simpa [seen] using z0),y,z]
  exact later_erasure_strict 2 1 front back (fun _ => 1) (by decide) (by decide) (by simp)

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.bool_count
#print axioms Green53MaskSpectrum.extremal_selections
#print axioms Green53MaskSpectrum.strict_selection_exchange
