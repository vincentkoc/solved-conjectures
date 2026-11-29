import Green51ColumnMaskCover

/-! # Coordinate and pair tests imply the certificate hypotheses -/

namespace Green51BooleanTable
open Finset
def ValidRows (S:Finset V) :=
  (∀ i:Fin 5,3≤(S.filter (fun v => v i=1)).card) ∧
  ∀ i j:Fin 5,i≠j → 3≤(S.filter (fun v => v i≠v j)).card

theorem unit_rows : (∀ i:Fin 5,(axes.filter (fun v => v i=1)).card=1) ∧
    ∀ i j:Fin 5,i≠j → (axes.filter (fun v => v i≠v j)).card=2 := by decide +kernel

theorem trim_rows {R:Finset ℕ} {p:V → Prop} [DecidablePred p] (three:3≤((model R).filter p).card) :
    3≤(axes.filter p).card+(R.filter (fun j => p (extra j))).card := by
  rw [model,filter_union] at three
  have sub : (R.image extra).filter p ⊆ (R.filter (fun j => p (extra j))).image extra := by
    intro z h
    obtain ⟨hz,hp⟩ := mem_filter.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hj,hp⟩,rfl⟩
  exact ((three.trans (card_union_le _ _)).trans (Nat.add_le_add_left ((card_le_card sub).trans card_image_le) _))

theorem valid_lower {R:Finset ℕ} (sub:R⊆range 16) (h:ValidRows (model R)) :
    read (fun j => decide (j∈R)) lower=true := by
  apply (read_every _ _).mpr
  intro f hf
  rcases List.mem_append.mp hf with axisMem|pairMem
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp axisMem
    let i:Fin 5 := ⟨v,List.mem_range.mp hv⟩
    apply (read_two _ _).mpr
    have le := trim_rows (h.1 i)
    rw [unit_rows.1 i] at le
    let L := (axis v).filter (fun j => decide (j∈R))
    have eq : L.toFinset=R.filter (fun j => extra j i=1) := by
      ext j
      simp only [L,List.mem_toFinset,List.mem_filter,axis_spec,decide_eq_true_eq,mem_filter]
      have cm (mj:j∈R) : j<16 := mem_range.mp (sub mj)
      have biff (b:Bool) : bit b=1 ↔ b=true := by cases b <;> decide
      rw [show extra j i=bit ((columns[j]!).testBit v) from rfl,biff]
      tauto
    have nd : L.Nodup := (List.nodup_range.filter _).filter _
    change 2≤L.length
    rw [←List.toFinset_card_of_nodup nd,eq]
    omega
  · obtain ⟨v,hv,hf⟩ := List.mem_flatMap.mp pairMem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
    let i:Fin 5 := ⟨v,List.mem_range.mp hv⟩
    let j:Fin 5 := ⟨u,(List.mem_range.mp hu).trans i.isLt⟩
    have ne : i≠j := by
      intro eq
      have same := congrArg Fin.val eq
      have lt := List.mem_range.mp hu
      change v=u at same
      omega
    have le := trim_rows (h.2 i j ne)
    rw [unit_rows.2 i j ne] at le
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<(R.filter (fun z => extra z i≠extra z j)).card by omega)
    obtain ⟨mem,diff⟩ := mem_filter.mp hp
    apply (read_inputs _ _).mpr
    refine ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp (sub mem)),?_⟩,by simpa using mem⟩
    change bit ((columns[p]!).testBit v)≠bit ((columns[p]!).testBit u) at diff
    cases lv:(columns[p]!).testBit v <;> cases lu:(columns[p]!).testBit u <;> simp_all [bit]

end Green51BooleanTable

#print axioms Green51BooleanTable.ValidRows
#print axioms Green51BooleanTable.unit_rows
#print axioms Green51BooleanTable.trim_rows
#print axioms Green51BooleanTable.valid_lower
