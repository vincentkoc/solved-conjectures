import Green51AffineRankTest
import Green51IndependentSevenBlocks
import Green51OddPointRepresentations

/-! # Arbitrarily many dispersed seven-term sums preserve avoidance -/

open Finset Green50Downsets Green51PairedTypes Green51TenDimensions Green51SaturationBounds
open scoped Classical Pointwise
namespace Green51DispersedSums
local notation "F" => ZMod 2
variable {m : ℕ}

def block (m : ℕ) (i : Fin m) := (({i} : Finset (Fin m)) ×ˢ (univ : Finset (Fin 7))).map (grid m)

theorem product_zero (I : Finset (Fin m)) :
    (∑p∈I ×ˢ (univ : Finset (Fin 7)),word p)=0 := by
  funext i
  rw [coordinate]
  apply (row_facts.2.2 _).mpr
  by_cases h : i∈I
  · right;ext j;simp [in_fibre,h]
  · left;ext j;simp [in_fibre,h]

theorem zero_blocks {T : Finset (Fin m → Cube 6)} (sub : T⊆points m) (z : (∑t∈T,t)=0) :
    ∃ I : Finset (Fin m), T=(I ×ˢ (univ : Finset (Fin 7))).map (grid m) := by
  obtain ⟨S,_,rfl⟩ := subset_map_iff.mp sub
  rw [sum_map] at z
  obtain ⟨I,rfl⟩ := product_of_zero S z
  exact ⟨I,rfl⟩

theorem zero_divides {T : Finset (Fin m → Cube 6)} (sub : T⊆points m) (z : (∑t∈T,t)=0) :
    7∣T.card := by
  obtain ⟨I,rfl⟩ := zero_blocks sub z
  simp [card_product]

theorem seven_count (m : ℕ) : (representations (points m) 7 0).card=m := by
  suffices h : (univ : Finset (Fin m)).card=(representations (points m) 7 0).card from h.symm.trans (by simp)
  apply card_bij (fun i _ => block m i)
  · intro i _
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr (subset_univ _),?_⟩,?_⟩
    · simp [block]
    · simpa only [block,sum_map,Function.comp_apply,grid,Function.Embedding.coeFn_mk] using product_zero ({i}:Finset (Fin m))
  · intro i _ j _ eq
    have e := Finset.map_injective (grid m) eq
    have hit : (i,(0:Fin 7))∈({i}:Finset (Fin m)) ×ˢ (univ : Finset (Fin 7)) := by simp
    have here : (i,(0:Fin 7))∈({j}:Finset (Fin m)) ×ˢ (univ : Finset (Fin 7)) := e ▸ hit
    exact mem_singleton.mp (mem_product.mp here).1
  · intro T h
    obtain ⟨v,z⟩ := mem_filter.mp h
    obtain ⟨sub,n⟩ := mem_powersetCard.mp v
    obtain ⟨I,rfl⟩ := zero_blocks sub z
    rw [card_map,card_product,card_univ,Fintype.card_fin] at n
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show I.card=1 by omega)
    exact ⟨i,mem_univ _,rfl⟩

theorem dispersed (m : ℕ) (pos : 0 < m) :
    let A := points m
    0∉A ∧ A.card=7*m ∧ (¬∃p,FlatAt (insert 0 A) p) ∧
      representations A 3 0=∅ ∧ representations A 5 0=∅ ∧ (representations A 7 0).card=m := by
  dsimp only
  have non : 0∉points m := by
    intro h
    obtain ⟨⟨i,j⟩,_,e⟩ := mem_map.mp h
    exact row_facts.2.1 j (by simpa [grid,word,Pi.single_apply] using congrFun e i)
  have cnt : (points m).card=7*m := by simp [points,mul_comm]
  have no_short {j : ℕ} (nd : ¬7∣j) : representations (points m) j 0=∅ := by
    apply eq_empty_iff_forall_notMem.mpr;intro T h
    obtain ⟨v,z⟩ := mem_filter.mp h
    obtain ⟨s,n⟩ := mem_powersetCard.mp v
    exact nd (n ▸ zero_divides s z)
  refine ⟨non,cnt,?_,no_short (by decide),no_short (by decide),seven_count m⟩
  intro h
  have large : 5≤(insert 0 (points m)).card := by rw [card_insert_of_notMem non,cnt];omega
  have no_zero {T : Finset (Fin m → Cube 6)} (sub : T⊆insert 0 (points m))
      (z : (∑t∈T,t)=0) (sz : T.card=4 ∨ T.card=6 ∨ T.card=16) : False := by
    by_cases hit : (0 : Fin m → Cube 6)∈T
    · have s : T.erase 0⊆points m := fun a ha => (mem_insert.mp (sub (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
      have sum := T.add_sum_erase id hit
      change 0+(∑a∈T.erase 0,a)=(∑a∈T,a) at sum
      rw [zero_add,z] at sum
      have d := zero_divides s sum
      rw [card_erase_of_mem hit] at d;omega
    · have s : T⊆points m := fun a ha => (mem_insert.mp (sub ha)).resolve_left (fun e => hit (e ▸ ha))
      have d := zero_divides s z;omega
  rcases (Green51AffineRankTest.affine_iff _ large).mp h with ⟨T,sub,c,z⟩|⟨T,sub,c,z,_⟩
  · exact no_zero sub z (c.elim Or.inl (fun b => Or.inr (Or.inl b)))
  · exact no_zero sub z (Or.inr (Or.inr c))

end Green51DispersedSums
#print axioms Green51DispersedSums.dispersed
