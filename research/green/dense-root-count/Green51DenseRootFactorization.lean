import Green51SmallRootCounting
import Green51FrameTransversalCounts

/-! # Factor sizes and frame encoding at half the ambient cardinality -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Green51BoundaryPairs Green51FibreGraphs Green51DirectionCounts Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem pow2_factor_split {c d m j : ℕ} (hc : 4≤ c) (prod : c*d=4*m) (pow : 4*m=2^j) :
    d=m ∨ 2*d≤ m := by
  obtain ⟨i,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show c∣2^j from ⟨d,(prod.trans pow).symm⟩)
  by_cases small : i<3
  · have upper : c≤4 := eq ▸ Nat.pow_le_pow_right (by decide : 0<2) (show i≤2 by omega)
    have four : c=4 := by omega
    rw [four] at prod
    omega
  · have large : 8≤ c := eq ▸ Nat.pow_le_pow_right (by decide : 0<2) (show 3≤ i by omega)
    have mul := Nat.mul_le_mul_right d large
    omega

theorem row_encoding {m j : ℕ} (pos : 0< m) (ord : Fintype.card V=8*m) (pow : 4*m=2^j)
    {B : Finset V} (hb : B∈irregularRows V (4*m)) :
    ∃ (C D : Finset V) (g : V×V×V), C∈shortSets V (4*m).sqrt ∧ D∈frameRows g m ∧ C+D=B := by
  obtain ⟨one,A,root,other⟩ := mem_filter.mp hb
  obtain ⟨sz,u,hu,only⟩ := unique_rows_data (by omega : 0<4*m) (by omega) B one
  obtain ⟨cross,cover⟩ := root_rows B u hu only A root
  obtain ⟨a,b,_⟩ := alternative_size hu only root other
  have take {C D : Finset V} (small : C.card≤ D.card) (hc : 4≤ C.card) (mixed : C+D=B)
      (squares : (C+C)∪(D+D)=univ.erase u) :
      ∃ (C D : Finset V) (g : V×V×V), C∈shortSets V (4*m).sqrt ∧ D∈frameRows g m ∧ C+D=B := by
    have prod := (direct_product_card mixed squares only).trans sz
    have sq := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left C.card small).trans_eq prod)
    obtain ⟨v,z,inj,avoid⟩ := triple_frame hu mixed squares only (by omega)
    exact ⟨C,D,(u,v,z),mem_biUnion.mpr ⟨C.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
      in_frameRows (g:=(u,v,z)) inj avoid (pow2_factor_split hc prod pow),mixed⟩
  rcases le_total (rows A 0).card (rows A 1).card with h|h
  · exact take h a cross cover
  · exact take h b (by rw [add_comm,cross]) (by rw [union_comm,cover])

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.pow2_factor_split
#print axioms Green51ExceptionalRoots.row_encoding
