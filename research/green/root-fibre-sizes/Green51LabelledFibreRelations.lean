import Green51FibreRelationValues

/-! # Excluded and required relations among distinct fibre labels -/

open scoped Pointwise

namespace Green51PossibleRootFibres

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

structure Layout (k : ℕ) (L : ℕ → V) : Prop where
  four : 4 ≤ k
  nonzero : L k ≠ 0
  distinct : ∀ {i j}, i < k → j < k → i ≠ j → L i ≠ L j
  apart : ∀ {i j}, i < k → j < k → L i + L j ≠ L k
  firstBlock : L 0 + L 1 + (L 2 + L 3) = L k
  complete : ∀ {i j}, i < j → j < k → ∃ a b, a < b ∧ b < k ∧
    disjointPairs (i,j) (a,b) = true ∧ L i + L j + (L a + L b) = L k

theorem excludes {k : ℕ} {L : ℕ → V} (h : Layout k L) {z : ℕ}
    (hz : forbidden k z = true) : value k L z ≠ 0 := by
  have mem := (is_forbidden k z).mp hz
  rcases List.mem_cons.mp mem with rfl | hs
  · simpa using h.nonzero
  rcases List.mem_append.mp hs with single | shifted
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp single
    obtain ⟨ij,jk⟩ := mem_pairIndices.mp hij
    rw [value_pair L (ij.trans jk) jk,ne_eq,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self]
    exact h.distinct (ij.trans jk) jk ij.ne
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp shifted
    obtain ⟨ij,jk⟩ := mem_pairIndices.mp hij
    rw [value_xor,value_singleton_bit L le_rfl,value_pair L (ij.trans jk) jk,
      ne_eq,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self]
    exact (h.apart (ij.trans jk) jk).symm

theorem hits {k : ℕ} {L : ℕ → V} (h : Layout k L) {E : List ℕ} (hm : E ∈ edges k) :
    ∃ z∈E, value k L z = 0 := by
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ij,jk⟩ := mem_pairIndices.mp hij
  obtain ⟨a,b,ab,bk,disj,eq⟩ := h.complete ij jk
  refine ⟨_,List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr ⟨mem_pairIndices.mpr ⟨ab,bk⟩,disj⟩,rfl⟩,?_⟩
  rw [value_xor,value_xor,value_singleton_bit L le_rfl,value_pair L (ij.trans jk) jk,
    value_pair L (ab.trans bk) bk,add_assoc,eq,ZModModule.add_self]

theorem initialValues {k : ℕ} {L : ℕ → V} (h : Layout k L) :
    ∀ z ∈ [0, 2 ^ k ^^^ 15], value k L z = 0 := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact value_zero _ _
  have four := h.four
  rw [show (15:ℕ) = (2^0 ^^^ 2^1) ^^^ (2^2 ^^^ 2^3) by decide]
  simp only [value_xor,value_singleton_bit L (show 0 ≤ k by omega),
    value_singleton_bit L (show 1 ≤ k by omega),value_singleton_bit L (show 2 ≤ k by omega),
    value_singleton_bit L (show 3 ≤ k by omega),value_singleton_bit L le_rfl,h.firstBlock,
    ZModModule.add_self]

theorem impossible_of_certificate {k fuel : ℕ} {cert : List ℕ}
    (checked : refute (edges k) (forbidden k) fuel [0, 2 ^ k ^^^ 15] cert = some []) (L : ℕ → V) :
    ¬ Layout k L := by
  intro h
  have stop := refute_sound (Z := fun z => value k L z = 0) (edges k)
    (fun a b ha hb => by rw [value_xor,ha,hb,add_zero]) (fun _ => excludes h)
    (fun _ => hits h) fuel _ cert (initialValues h)
  rw [checked] at stop
  contradiction

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.Layout
#print axioms Green51PossibleRootFibres.excludes
#print axioms Green51PossibleRootFibres.hits
#print axioms Green51PossibleRootFibres.initialValues
#print axioms Green51PossibleRootFibres.impossible_of_certificate
