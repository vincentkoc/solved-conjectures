import Green51PartialForestEquations
import Green51SparseCosetOccupancy

/-! # An independent forest inside a crowded sample block -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51RectangularGraphFlats
open scoped Classical
variable {A Y : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [AddCommGroup Y] [DecidableEq Y]

noncomputable def active_rows (C : Finset (A×A×Y)) (f : A→Y) := C.filter fun p => holds p f

theorem ends_card_limit (ps : List (A×A×Y)) : (ends ps).card≤2*ps.length := by
  induction ps with
  | nil => simp [ends]
  | cons p ps ih =>
    rw [ends,List.length_cons]
    have h := card_insert_le p.1 (insert p.2.1 (ends ps))
    have h' := card_insert_le p.2.1 (ends ps)
    omega

theorem internal_budget (C : Finset (A×A×Y)) (f : A→Y) (H : Finset A)
    (inside : ∀ p∈active_rows C f, p.1∈H ∧ p.2.1∈H) : (active_rows C f).card≤H.card^2 := by
  let map := fun p : A×A×Y => (p.1,p.2.1)
  have inj : Set.InjOn map (active_rows C f) := by
    rintro ⟨x,y,z⟩ hx ⟨x',y',z'⟩ hy eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have hz := (mem_filter.mp hx).2
    have hz' := (mem_filter.mp hy).2
    simp only [holds] at hz hz'
    simpa using hz.symm.trans hz'
  have sub : (active_rows C f).image map⊆H×ˢH := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr (inside p hp)
  simpa [card_image_of_injOn inj,pow_two] using card_le_card sub

theorem extract_forest (C : Finset (A×A×Y)) (f : A→Y)
    (symm : ∀ p∈C, (p.2.1,p.1,p.2.2)∈C) (loops : ∀ p∈C, p.1≠p.2.1)
    (r : ℕ) (many : 4*r^2<(active_rows C f).card) :
    ∃ ps : List (A×A×Y), ps.length=r ∧ fresh ps ∧ (∀ p∈ps, p∈C ∧ holds p f) := by
  induction r with
  | zero => exact ⟨[],rfl,trivial,by simp⟩
  | succ r ih =>
    obtain ⟨ps,sz,good,used⟩ := ih (by nlinarith only [many,Nat.zero_le r])
    have out : ∃ p∈active_rows C f, p.1∉ends ps ∨ p.2.1∉ends ps := by
      by_contra! h
      have lim := internal_budget C f (ends ps) h
      have cap := Nat.pow_le_pow_left ((ends_card_limit ps).trans_eq (congrArg (2*·) sz)) 2
      nlinarith only [many,lim,cap,Nat.zero_le r]
    obtain ⟨p,hp,away⟩ := out
    obtain ⟨inC,ok⟩ := mem_filter.mp hp
    have add (a : A×A×Y) (ha : a∈C) (hit : holds a f) (new : a.1∉ends ps) :
        ∃ qs : List (A×A×Y), qs.length=r+1 ∧ fresh qs ∧ (∀ q∈qs, q∈C ∧ holds q f) := by
      exact ⟨a::ps,by simp [sz],⟨loops _ ha,new,good⟩,fun q h => (List.mem_cons.mp h).elim (fun eq => eq ▸ ⟨ha,hit⟩) (used q)⟩
    rcases away with a|b
    · exact add p inC ok a
    · exact add (p.2.1,p.1,p.2.2) (symm p inC) (by simpa [holds,add_comm] using ok) b

noncomputable def busy_block (C : Finset (A×A×Y)) (r : ℕ) : Finset (A→Y) :=
  univ.filter fun f => 4*r^2<(active_rows C f).card

theorem forest_frequency (C : Finset (A×A×Y)) (r : ℕ) (B : Finset (A→Y))
    (found : ∀ f∈B, ∃ ps : List (A×A×Y), ps.length=r ∧ fresh ps ∧ (∀ p∈ps, p∈C ∧ holds p f)) :
    B.card*Fintype.card Y^r ≤ C.card^r*Fintype.card Y^Fintype.card A := by
  classical
  let series := fun v : Fin r → ↥C => List.ofFn fun i => (v i).val
  let family := fun v : Fin r → ↥C => if fresh (series v) then equations (series v) else ∅
  have sub : B ⊆ univ.biUnion family := by
    intro f hf
    obtain ⟨ps,sz,fr,ok⟩ := found f hf
    let v : Fin r → ↥C := fun i => ⟨ps.get (i.cast sz.symm),(ok _ (List.get_mem ..)).1⟩
    have eq : series v=ps := by
      apply List.ext_getElem
      · simp [series,sz]
      · intro i hi hj
        simp [series,v,List.get_eq_getElem]
    exact mem_biUnion.mpr ⟨v,mem_univ _,by
      dsimp only [family];rw [eq,if_pos fr]
      exact mem_filter.mpr ⟨mem_univ _,fun p hp => (ok p hp).2⟩⟩
  apply (Nat.mul_le_mul_right _ (card_le_card sub)).trans
  have bound : ∀ v : Fin r → ↥C, (family v).card*Fintype.card Y^r ≤ Fintype.card Y^Fintype.card A := by
    intro v
    dsimp only [family]
    split_ifs with h
    · simpa [series] using (fresh_card _ h).le
    · simp
  simpa [Fintype.card_fun] using scaled_union_le univ family _ _ (fun v _ => bound v)

theorem busy_count (C : Finset (A×A×Y)) (r : ℕ)
    (symm : ∀ p∈C, (p.2.1,p.1,p.2.2)∈C) (loops : ∀ p∈C, p.1≠p.2.1) :
    (busy_block C r).card*Fintype.card Y^r ≤ C.card^r*Fintype.card Y^Fintype.card A := by
  exact forest_frequency C r _ fun f hf => extract_forest C f symm loops r (mem_filter.mp hf).2

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.active_rows
#print axioms Green51RectangularGraphFlats.ends_card_limit
#print axioms Green51RectangularGraphFlats.internal_budget
#print axioms Green51RectangularGraphFlats.extract_forest
#print axioms Green51RectangularGraphFlats.busy_block
#print axioms Green51RectangularGraphFlats.busy_count
#print axioms Green51RectangularGraphFlats.forest_frequency
