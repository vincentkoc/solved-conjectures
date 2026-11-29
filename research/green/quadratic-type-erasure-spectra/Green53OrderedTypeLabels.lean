import Green53SelectorTypeSaturation

/-! # The observed label types at successive triangular coordinates -/

open scoped Pointwise

open scoped Classical
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {V : Type*}

noncomputable def seen (tag : V→ℕ) (Y : Set V) (i : ℕ) : Bool := decide (∃ v∈Y,tag v=i)

noncomputable def type_flags (d : ℕ) (tag : V→ℕ) (Y : Set V) : List Bool :=
  (List.range d).map (fun i => seen tag Y (i+1))

def higher_type (d : ℕ) (tag : V→ℕ) (p : F × V) := if p.1=0 then tag p.2 else d+1

theorem old_seen (d : ℕ) (tag : V→ℕ) (Y : Set (F × V)) {i : ℕ} (hi : i≤d) :
    seen (higher_type d tag) Y i=seen tag (old_section Y) i := by
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨⟨a,v⟩,hv,he⟩
    by_cases h : a=0
    · subst a
      exact ⟨v,hv,by simpa [higher_type] using he⟩
    · simp [higher_type,h] at he
      omega
  · rintro ⟨v,hv,ht⟩
    exact ⟨(0,v),hv,by simp [higher_type,ht]⟩

theorem newest_seen (d : ℕ) (tag : V→ℕ) (bound : ∀ v,tag v≤d) (Y : Set (F × V)) :
    seen (higher_type d tag) Y (d+1)=new_section Y := by
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨⟨a,v⟩,hv,he⟩
    rcases (show ∀ a : F,a=0 ∨ a=1 from by decide) a with rfl|rfl
    · simp [higher_type] at he
      have h := bound v
      omega
    · exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨(1,v),hv,by simp [higher_type]⟩

theorem higher_flags (d : ℕ) (tag : V→ℕ) (bound : ∀ v,tag v≤d) (Y : Set (F × V)) :
    type_flags (d+1) (higher_type d tag) Y=type_flags d tag (old_section Y)++[new_section Y] := by
  unfold type_flags
  rw [List.range_succ,List.map_append,List.map_singleton,newest_seen d tag bound Y]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact old_seen d tag Y (List.mem_range.mp hi)

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.seen
#print axioms Green53MaskSpectrum.type_flags
#print axioms Green53MaskSpectrum.higher_type
#print axioms Green53MaskSpectrum.old_seen
#print axioms Green53MaskSpectrum.newest_seen
#print axioms Green53MaskSpectrum.higher_flags
