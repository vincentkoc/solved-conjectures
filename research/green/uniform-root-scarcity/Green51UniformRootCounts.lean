import Green51FivePointFibre
import Green51UniformTransversalProfiles
import Green51SmallRootCounting

/-! # A uniform finite count at every feasible outside size -/

open scoped Pointwise

namespace Green51RootScarcity
open Green51ExceptionalRoots Green51OneHoleRoots Green51BoundaryPairs Green51FibreGraphs Green51DirectionCounts Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem row_witness {k : ℕ} (pos : 0< k) (big : 1< Fintype.card V)
    {B : Finset V} (hb : B∈irregularRows V k) :
    ∃ (C D : Finset V) (g : V×V×V), C∈shortSets V k.sqrt ∧ D∈eligibleRows g k ∧ C+D=B := by
  obtain ⟨one,A,root,other⟩ := mem_filter.mp hb
  obtain ⟨sz,u,hu,only⟩ := unique_rows_data pos big B one
  obtain ⟨cross,cover⟩ := root_rows B u hu only A root
  obtain ⟨a,b,_⟩ := alternative_size hu only root other
  have take {C D : Finset V} (small : C.card≤ D.card) (hc : 4≤ C.card) (mixed : C+D=B)
      (squares : (C+C)∪(D+D)=univ.erase u) :
      ∃ (C D : Finset V) (g : V×V×V), C∈shortSets V k.sqrt ∧ D∈eligibleRows g k ∧ C+D=B := by
    have prod := (direct_product_card mixed squares only).trans sz
    have sq := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left C.card small).trans_eq prod)
    obtain ⟨v,z,inj,avoid⟩ := triple_frame hu mixed squares only (by omega)
    exact ⟨C,D,(u,v,z),mem_biUnion.mpr ⟨C.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
      mem_eligibleRows (g:=(u,v,z)) inj avoid hc (five_impossible mixed squares only) prod,mixed⟩
  rcases le_total (rows A 0).card (rows A 1).card with h|h
  · exact take h a cross cover
  · exact take h b (by rw [add_comm,cross]) (by rw [union_comm,cover])

theorem uniform_bound {m k : ℕ} (ord : Fintype.card V=8*m) (pos : 0< k) (valid : k≤4*m) :
    (irregularRows V k).card≤(k.sqrt+1)*(8*m)^(k.sqrt+3)*(k+1)*((4*m).choose k*2^(3*k/4)) := by
  let reps := (univ : Finset (V×V×V)).biUnion fun g => eligibleRows g k
  let short := shortSets V k.sqrt
  have enc : irregularRows V k ⊆ (short×ˢreps).image (fun z => z.1+z.2) := by
    intro B hB
    obtain ⟨C,D,g,hc,hd,eq⟩ := row_witness pos (by omega) hB
    exact mem_image.mpr ⟨(C,D),mem_product.mpr ⟨hc,mem_biUnion.mpr ⟨g,mem_univ _,hd⟩⟩,eq⟩
  have rep : reps.card ≤ (8*m)^3*((k+1)*((4*m).choose k*2^(3*k/4))) := by
    have b := (card_biUnion_le (s:=(univ : Finset (V×V×V))) (t:=fun g => eligibleRows g k)).trans
      (sum_le_sum (s:=univ) (fun g _ => eligibleRows_card ord valid g))
    simpa [reps,Fintype.card_prod,ord,pow_succ,Nat.mul_assoc] using b
  have sizes := (card_le_card enc).trans card_image_le
  rw [card_product] at sizes
  apply sizes.trans
  have e := Nat.mul_le_mul (shortSets_card V k.sqrt) rep
  rw [ord] at e
  exact e.trans_eq (by rw [pow_add]; ring)

end Green51RootScarcity

#print axioms Green51RootScarcity.row_witness
#print axioms Green51RootScarcity.uniform_bound
