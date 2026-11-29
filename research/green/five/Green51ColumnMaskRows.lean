import Green51ColumnMaskParity

/-! # The five coordinates of a mask sum -/

namespace Green51BooleanTable
open Finset
abbrev V := Fin 5 → ZMod 2
def extra (j:ℕ) : V := fun i => bit ((columns[j]!).testBit i.val)
def unit (i:Fin 5) : V := Pi.single i 1
def side (R:Finset ℕ) (a:ℕ) := R.filter (fun j => a.testBit j=false)
def residue (R:Finset ℕ) (a:ℕ) : V := ∑ j∈side R a,extra j

theorem axis_spec (i j:ℕ) : j∈axis i ↔ j<16 ∧ (columns[j]!).testBit i=true := by simp [axis]

theorem axis_read (R:Finset ℕ) (sub:R⊆range 16) (a:ℕ) (i:Fin 5) :
    bit (read (fun j => decide (j∈R)) (sumBits (inputFrom ((axis i.val).filter (fun j => !(a.testBit j))))))=
      residue R a i := by
  let L := (axis i.val).filter (fun j => !(a.testBit j))
  have nd : L.Nodup := ((List.nodup_range.filter _).filter _)
  rw [read_parity]
  change (L.map (fun j => bit (decide (j∈R)))).sum=_
  rw [←List.sum_toFinset _ nd]
  change _ = (∑ j∈side R a,extra j) i
  rw [Finset.sum_apply]
  let U := range 16
  have lsub : L.toFinset⊆U := by
    intro j hj
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
    exact mem_range.mpr ((axis_spec _ _).mp h).1
  have rsub : side R a⊆U := (filter_subset _ _).trans sub
  rw [sum_subset_zero_on_sdiff lsub (f:=fun j => bit (decide (j∈R))) (g:=fun j =>
      if j∈L.toFinset then bit (decide (j∈R)) else 0) (by simp_all) (by simp_all)]
  rw [sum_subset_zero_on_sdiff rsub (f:=fun j => extra j i) (g:=fun j =>
      if j∈side R a then extra j i else 0) (by simp_all) (by simp_all)]
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  simp [L,axis_spec,lt,side,extra,bit]
  split_ifs <;> simp_all

theorem pattern_rows (R:Finset ℕ) (sub:R⊆range 16) {a b:ℕ}
    (h:read (fun j => decide (j∈R)) (onePattern a b)=true) :
    ∀ i:Fin 5,residue R a i=1 ∨ residue R b i=1 := by
  intro i
  have h' := (read_every _ _).mp h _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
  change (_ || _)=true at h'
  simp only [Bool.or_eq_true] at h'
  rcases h' with l|r
  · left;rw [←axis_read R sub a i,l];rfl
  · right;rw [←axis_read R sub b i,r];rfl

theorem mask_disjoint : ∀ p∈masks,p.1 &&& p.2=0 := by decide +kernel

end Green51BooleanTable

#print axioms Green51BooleanTable.V
#print axioms Green51BooleanTable.extra
#print axioms Green51BooleanTable.unit
#print axioms Green51BooleanTable.side
#print axioms Green51BooleanTable.residue
#print axioms Green51BooleanTable.axis_spec
#print axioms Green51BooleanTable.axis_read
#print axioms Green51BooleanTable.pattern_rows
#print axioms Green51BooleanTable.mask_disjoint
