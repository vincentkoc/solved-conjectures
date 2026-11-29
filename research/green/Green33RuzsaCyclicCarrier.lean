import Green33RuzsaFiniteRigidity

/-! Transport through the cyclic group of order p(p−1), allowing every common
translate, reflection center and choice of cyclic coordinates. -/
namespace Green33RuzsaRows
open Finset
open scoped Pointwise

variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p

def order (p : ℕ) [h : Fact p.Prime] : ℕ+ := ⟨(p-1)*p,Nat.mul_pos (by have := h.out.two_le;omega) h.out.pos⟩

/-- Chinese remaindering and cyclicity of the multiplicative group of the prime field. -/
noncomputable def cyclicModel (p : ℕ) [h : Fact p.Prime] : ZMod (order p) ≃+ Space (ZMod p) := by
  classical
  let U := (ZMod p)ˣ
  have size : Nat.card (Additive U)=p-1 := by
    change Nat.card (ZMod p)ˣ=_
    rw [Nat.card_eq_fintype_card,ZMod.card_units]
  let f : ZMod (p-1) ≃+ Additive U := size ▸ zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic (Additive U))
  have cp : (p-1).Coprime p := (Nat.coprime_self_sub_left h.out.one_le).mpr (by simp)
  exact (ZMod.chineseRemainder cp).toAddEquiv.trans (f.prodCongr (AddEquiv.refl _))

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def chart (e : G ≃+ Space F) (b : G) : G ≃ Space F :=
  (Equiv.addRight (-b)).trans e.toEquiv

/-- Two graph translates in G. The parameter b shifts both layers and t
specifies the reflection center before that common translation. -/
def carrierAt (e : G ≃+ Space F) (b t : G) : Finset G :=
  (carrier (e t).1.toMul (e t).2).map (chart e b).symm.toEmbedding

omit [Fintype G] in
private theorem sum_map (e : G ≃+ Space F) (b : G) (A : Finset G) :
    A.map (chart e b).toEmbedding+A.map (chart e b).toEmbedding =
      (A+A).map (chart e (b+b)).toEmbedding := by
  have eq (x y : G) : chart e b x+chart e b y=chart e (b+b) (x+y) := by
    change e (x+-b)+e (y+-b)=e (x+y+-(b+b))
    rw [←map_add];congr 1;abel
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hc
    exact mem_map.mpr ⟨x+y,add_mem_add hx hy,(eq x y).symm⟩
  · intro hz
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    exact mem_add.mpr ⟨_,mem_map_of_mem _ hx,_,mem_map_of_mem _ hy,eq x y⟩

/-- The finite obstruction for arbitrary subsets of any isomorphic group. -/
theorem transported_rigidity (large : 256≤p) (e : G ≃+ Space F) (b t : G) (A : Finset G) :
    let u := (A\carrierAt e b t).card
    let h := (univ\(A+A)).card
    (2*p+u)*p+4*u^2≤(A.card+10)*p+8*h+8*u*A.card+4*u+2*p*(160*p.sqrt+17) := by
  dsimp only
  let E := chart e b
  let V := A.map E.toEmbedding
  let C := carrier (e t).1.toMul (e t).2
  have out : (A\carrierAt e b t).map E.toEmbedding=V\C := by
    ext z
    obtain ⟨a,rfl⟩ := E.surjective z
    simp [V,carrierAt,C,E]
  have uc : (V\C).card=(A\carrierAt e b t).card := by rw [←out,card_map]
  have mass := finite_rigidity large (e t).1.toMul (e t).2 V
  dsimp only at mass
  change (2*p+(V\C).card)*p+4*(V\C).card^2≤_ at mass
  have holes : (univ\(V+V)).card=(univ\(A+A)).card := by
    simp only [card_sdiff_of_subset (subset_univ _),card_univ,V,E,sum_map,card_map]
    rw [Fintype.card_congr e.symm.toEquiv]
  simpa only [C,uc,holes,V,card_map] using mass

theorem carrierAt_holes (e : G ≃+ Space F) (b t : G) :
    let L := carrierAt e b t
    let C := carrier (e t).1.toMul (e t).2
    (univ\(L+L)).card=(univ\(C+C)).card := by
  dsimp only
  have eq : (carrierAt e b t).map (chart e b).toEmbedding=carrier (e t).1.toMul (e t).2 := by
    ext z
    simp [carrierAt]
  calc _ = (univ\((carrierAt e b t).map (chart e b).toEmbedding+
      (carrierAt e b t).map (chart e b).toEmbedding)).card := by
        rw [sum_map]
        simp only [card_sdiff_of_subset (subset_univ _),card_univ,card_map]
        rw [Fintype.card_congr e.toEquiv]
       _ = _ := by rw [eq]

#print axioms carrierAt_holes
#print axioms cyclicModel
#print axioms carrierAt
#print axioms transported_rigidity
end Green33RuzsaRows
