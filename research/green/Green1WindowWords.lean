import Green1DyadicBoundaryStates

/-! Every subset of the integer towers corresponds to its binary choices in each layer. -/

open Finset Green1DyadicTowerEncoding Green1DyadicBoundaryStates Green1StateProfiles Green1DyadicWindowTransfers

namespace Green1WindowWords

def digits (a : Digit) : Finset (Fin 3) := univ.filter fun t => a.val.testBit t.val

theorem digit_card : ∀ a : Digit, (digits a).card = weight a.val := by decide +kernel

def labels : List Digit → Finset (ℕ × Fin 3)
  | [] => ∅
  | a::w => (digits a).image (fun t => (0,t)) ∪ (labels w).image (fun p => (p.1+1,p.2))

def chosen (w : List Digit) : Finset ℕ := (labels w).image value

theorem mem_labels (w : List Digit) (i : ℕ) (t : Fin 3) :
    (i,t) ∈ labels w ↔ (atLayer w i).val.testBit t.val := by
  induction w generalizing i with
  | nil => simp [labels, atLayer]
  | cons a w ih =>
    cases i with
    | zero => simp [labels,digits,atLayer]
    | succ i =>
      simp only [labels,mem_union,mem_image,Prod.mk.injEq,Nat.zero_ne_add_one,false_and,
        Prod.exists,Nat.add_left_inj,
        List.getElem?_cons_succ,atLayer] at *
      simpa using ih i

theorem card_labels (w : List Digit) : (labels w).card = size w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : Disjoint ((digits a).image fun t => (0,t)) ((labels w).image fun p => (p.1+1,p.2)) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      obtain ⟨p,_,e⟩ := mem_image.mp hy
      exact Nat.succ_ne_zero _ (congrArg Prod.fst e)
    have shift : Function.Injective (fun p : ℕ × Fin 3 => (p.1+1,p.2)) := by
      rintro ⟨i,t⟩ ⟨j,u⟩ he
      change (i+1,t)=(j+1,u) at he
      simpa only [Prod.mk.injEq,Nat.add_left_inj] using he
    rw [labels, card_union_of_disjoint h, card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),
      card_image_of_injective _ shift,
      digit_card, ih]
    rfl

theorem card_chosen (w : List Digit) : (chosen w).card = size w := by
  rw [chosen,card_image_of_injective _ value_injective,card_labels]

theorem mem_chosen (w : List Digit) (i : ℕ) (t : Fin 3) :
    value (i,t) ∈ chosen w ↔ (atLayer w i).val.testBit t.val := by
  rw [chosen,mem_image,← mem_labels]
  exact ⟨fun ⟨p,hp,e⟩ => value_injective e ▸ hp, fun h => ⟨_,h,rfl⟩⟩

theorem chosen_subset (w : List Digit) : chosen w ⊆ tower w.length := by
  intro x hx
  obtain ⟨⟨i,t⟩,hp,rfl⟩ := mem_image.mp hx
  refine mem_tower.mpr ⟨i,?_,t,rfl⟩
  apply Classical.byContradiction
  intro hn
  have h := (mem_labels w i t).mp hp
  simp [atLayer,List.getElem?_eq_none (by omega : w.length ≤ i)] at h

def ofBits (f : Fin 3 → Bool) : Digit := ⟨(f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat, by
  cases f 0 <;> cases f 1 <;> cases f 2 <;> decide⟩

theorem ofBits_spec : ∀ (f : Fin 3 → Bool) (t : Fin 3), (ofBits f).val.testBit t.val = f t := by
  decide +kernel

theorem represents {n : ℕ} {S : Finset ℕ} (hs : S ⊆ tower n) :
    ∃ w : List Digit, w.length=n ∧ chosen w=S := by
  let f (i : Fin n) := ofBits (fun t => decide (value (i.val,t) ∈ S))
  let w := List.ofFn f
  have hw : w.length=n := by simp [w]
  have bits (i : ℕ) (hi : i<n) (t : Fin 3) :
      value (i,t) ∈ chosen w ↔ value (i,t) ∈ S := by
    rw [mem_chosen]
    simp [w,atLayer,hi,f,ofBits_spec]
  refine ⟨w,hw,Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hr := chosen_subset w hx
    rw [hw] at hr
    obtain ⟨i,hi,t,rfl⟩ := mem_tower.mp hr
    exact (bits i hi t).mp hx
  · intro x hx
    obtain ⟨i,hi,t,rfl⟩ := mem_tower.mp (hs hx)
    exact (bits i hi t).mpr hx

end Green1WindowWords
