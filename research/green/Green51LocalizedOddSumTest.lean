import Green51AffineRankTest
import Green51MarkedRelationRank

/-! # Local odd-sum criterion for a new affine three-space -/

open Finset Green50Downsets Green51PairedTypes Green51TenDimensions
open scoped Classical Pointwise
namespace Green51SaturationBounds
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

private theorem subset_if_missing {A B : Finset G} {x : G} (sub : B⊆insert x A) (miss : x∉B) :
    B⊆A := fun y hy => (mem_insert.mp (sub hy)).resolve_left (fun e => miss (e ▸ hy))

private theorem strip {A S : Finset G} {x : G} (sub : S⊆insert x A) (hit : x∈S)
    (zero : (∑s∈S,s)=0) : S.erase x∈representations A (S.card-1) x := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card_erase_of_mem hit⟩,?_⟩
  · intro y h
    exact (mem_insert.mp (sub (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  · have sum := S.add_sum_erase id hit
    change x+(∑y∈S.erase x,y)=(∑y∈S,y) at sum
    exact add_left_cancel ((sum.trans zero).trans (ZModModule.add_self x).symm)

theorem sixteen_iff_seven {B : Finset G} (size : B.card=16) (free : ¬FlatAt B 0)
    (total : (∑b∈B,b)=0) {x : G} (hit : x∈B) :
    (∃p,FlatAt B p) ↔ 7≤(representations (B.erase x) 7 x).card := by
  have count := marked_multiplicity size free total hit
  constructor
  · intro flat
    have bound : Module.finrank F (directions B)≤11 := by
      rcases (Green51AffineRankTest.affine_iff B (by omega)).mp flat with short|⟨T,sub,c,_,rank⟩
      · exact False.elim (free ((flat_zero _).mpr ((Green51SparseDimensions.linear_three_iff B (by omega)).mpr short)))
      · exact eq_of_subset_of_card_le sub (size.trans c.symm).le ▸ rank
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤14-Module.finrank F (directions B) by omega)
    omega
  · intro many
    apply Green51AffineRankTest.of_sixteen B size total
    by_contra! high
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show 14-Module.finrank F (directions B)≤2 by omega)
    omega

theorem insertion_test {A : Finset G} (large : 5≤A.card) (safe : ¬∃p,FlatAt A p) {x : G} (fresh : x∉A) :
    (∃p,FlatAt (insert x A) p) ↔ (representations A 3 x).Nonempty ∨ (representations A 5 x).Nonempty ∨
      ∃D⊆A,D.card=15 ∧ (∑s∈D,s)=x ∧ 7≤(representations D 7 x).card := by
  have le := large.trans (card_le_card (subset_insert x A))
  have extend {D : Finset G} (sub : D⊆A) : x∉D := fun hx => fresh (sub hx)
  constructor
  · intro h
    by_cases lin : FlatAt (insert x A) 0
    · obtain ⟨S,sub,c,z⟩ := (Green51SparseDimensions.linear_three_iff (insert x A) le).mp ((flat_zero _).mp lin)
      have mem : x∈S := by
        by_contra miss
        exact safe ⟨0,(flat_zero _).mpr ((Green51SparseDimensions.linear_three_iff A large).mpr
          ⟨S,subset_if_missing sub miss,c,z⟩)⟩
      have short := strip sub mem z
      rcases c with c|c
      · exact Or.inl ⟨_,by simpa only [c] using short⟩
      · exact Or.inr (Or.inl ⟨_,by simpa only [c] using short⟩)
    · obtain ⟨p,W,d,inside⟩ := h
      obtain ⟨B,sub,bs,z,flat⟩ := sixteen_relation_for lin p W d inside
      have hit : x∈B := by
        by_contra miss
        exact safe ⟨p,W,d,fun _ hz => add_subset_add (subset_if_missing sub miss) (subset_if_missing sub miss) (flat hz)⟩
      have witness : Witness B := ⟨bs,fun ⟨J,k,m⟩ => lin ⟨J,k,fun _ hz => add_subset_add sub sub (m hz)⟩,p,W,d,flat⟩
      refine Or.inr (Or.inr ⟨B.erase x,fun y hy => (mem_insert.mp (sub (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1,?_,?_,?_⟩)
      · rw [card_erase_of_mem hit,bs]
      · exact (mem_filter.mp (strip sub hit z)).2
      · exact (sixteen_iff_seven bs witness.2.1 z hit).mp witness.2.2
  · have short {j : ℕ} (which : j=3 ∨ j=5) (h : (representations A j x).Nonempty) : ∃p,FlatAt (insert x A) p := by
      obtain ⟨T,ht⟩ := h
      obtain ⟨m,z⟩ := mem_filter.mp ht
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
      refine ⟨0,(flat_zero _).mpr ((Green51SparseDimensions.linear_three_iff (insert x A) le).mpr
        ⟨insert x T,insert_subset_insert x sub,?_,?_⟩)⟩
      · rw [card_insert_of_notMem (extend sub),sz];omega
      · rw [sum_insert (extend sub),z,ZModModule.add_self]
    rintro (h|h|⟨D,sub,n,z,m⟩)
    · exact short (Or.inl rfl) h
    · exact short (Or.inr rfl) h
    · have localSub := insert_subset_insert x sub
      have widen {p} : FlatAt (insert x D) p → FlatAt (insert x A) p :=
        fun ⟨W,d,h⟩ => ⟨W,d,fun _ hz => add_subset_add localSub localSub (h hz)⟩
      by_cases flat : FlatAt (insert x D) 0
      · exact ⟨0,widen flat⟩
      have bs : (insert x D).card=16 := by rw [card_insert_of_notMem (extend sub),n]
      have t : (∑s∈insert x D,s)=0 := by rw [sum_insert (extend sub),z,ZModModule.add_self]
      have ex := (sixteen_iff_seven bs flat t (mem_insert_self x D)).mpr (by simpa [extend sub] using m)
      obtain ⟨p,ok⟩ := ex
      exact ⟨p,widen ok⟩

/-- Outside the shorter odd sums, every blocked point has seven distinct seven-term representations. -/
theorem blocked {A : Finset G} (large : 5≤A.card) (safe : ¬∃p,FlatAt A p) {x : G}
    (bad : ∃p,FlatAt (insert x A) p) :
    (representations A 3 x).Nonempty ∨ (representations A 5 x).Nonempty ∨
      7≤(representations A 7 x).card := by
  have fresh : x∉A := fun hx => safe (by rwa [insert_eq_of_mem hx] at bad)
  rcases (insertion_test large safe fresh).mp bad with h|h|⟨D,sub,_,_,count⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (count.trans (card_le_card ?_)))
    intro T h
    obtain ⟨inside,e⟩ := mem_filter.mp h
    obtain ⟨old,n⟩ := mem_powersetCard.mp inside
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨old.trans sub,n⟩,e⟩

end Green51SaturationBounds
#print axioms Green51SaturationBounds.insertion_test
