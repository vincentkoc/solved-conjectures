import Green33AllOddBinaryBases

/-! # Directions from binary parabola graphs with vector-valued parameters -/

open Finset
open scoped Classical

namespace Green33EvenSpaceParabola

variable {F Y : Type*} [Field F] [CharP F 2] [AddCommGroup Y] [Module F Y] [Fintype Y]

abbrev Space (F Y : Type*) := (F × F) × (Y × Y)

def AllLines (P : Finset (Space F Y)) : Prop :=
  ∀ z : Space F Y, z≠0 → ∃ c : F, c≠0 ∧ ∃ x∈P, ∃ y∈P, x-y=c • z

private def graph (p : F × Y × Y) : Space F Y := ((p.1,p.1^2),p.2)
private def patch (i : Fin 4) (y : Y) : Space F Y :=
  ![((0,0),(y,0)),((0,0),(0,y)),((0,1),(0,y)),((1,0),(0,y))] i

/-- A two-basis in parameter space covers all directions with nonzero first
two coordinates. Four copies of the parameter space Y cover their complement. -/
theorem graph_with_patch (S : Finset (F × Y × Y))
    (h : ∀ z, ∃ x∈S, ∃ y∈S, x+y=z) :
    ∃ P : Finset (Space F Y), P.card ≤ S.card+4*Fintype.card Y ∧ AllLines P := by
  classical
  let Q := (univ : Finset (Fin 4 × Y)).image (fun p => patch (F:=F) p.1 p.2)
  let P := S.image graph ∪ Q
  have pg (p) (hp : p∈S) : graph p ∈ P := mem_union_left _ (mem_image_of_mem _ hp)
  have pp (i : Fin 4) (y : Y) : patch i y ∈ P := mem_union_right _ (mem_image.mpr ⟨(i,y),mem_univ _,rfl⟩)
  refine ⟨P,(card_union_le ..).trans (Nat.add_le_add card_image_le ?_),?_⟩
  · exact card_image_le.trans (by simp [Fintype.card_prod])
  rintro ⟨⟨a,b⟩,u,v⟩ nz
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      exact ⟨1,one_ne_zero,_,pp 0 u,_,pp 1 (-v),by ext <;> simp [patch]⟩
    · exact ⟨b⁻¹,inv_ne_zero hb,_,pp 0 (b⁻¹ • u),_,pp 2 (-(b⁻¹ • v)),by
        ext <;> simp [patch,hb,CharTwo.neg_eq,smul_eq_mul]⟩
  by_cases hb : b=0
  · subst b
    exact ⟨a⁻¹,inv_ne_zero ha,_,pp 0 (a⁻¹ • u),_,pp 3 (-(a⁻¹ • v)),by
      ext <;> simp [patch,ha,CharTwo.neg_eq,smul_eq_mul]⟩
  let c := b/a^2
  have hc : c≠0 := div_ne_zero hb (pow_ne_zero _ ha)
  obtain ⟨⟨x,p⟩,hx,⟨y,r⟩,hy,eq⟩ := h (c*a,c • (u,v))
  have e : x+y=c*a := congrArg Prod.fst eq
  have er : p+r=c • (u,v) := congrArg Prod.snd eq
  have es : x^2+y^2=c*b := by
    rw [←CharTwo.add_sq,e]
    dsimp [c]
    field_simp
  refine ⟨c,hc,_,pg _ hx,_,pg _ hy,?_⟩
  have neg (p : Y × Y) : -p=p := by
    have k : (-1:F)=1 := CharTwo.neg_eq _
    simpa only [neg_one_smul,one_smul] using congrArg (fun a : F => a • p) k
  exact Prod.ext (Prod.ext (by simpa [graph,sub_eq_add_neg,CharTwo.neg_eq] using e)
    (by simpa [graph,sub_eq_add_neg,CharTwo.neg_eq] using es))
    (by simpa [graph,sub_eq_add_neg,neg] using er)

#print axioms graph_with_patch

open Green33AllOddBinaryBases Green33PowerBasisMinimum Green33MultiplicityGraphLift
  Green33BinaryDirections

/-- Half the odd binary dimension of the parameter space, rounded down. -/
def index (m s : ℕ) := m + (2*m+1)*s

/-- In dimension `2s+2` there are full direction sets of size bounded by the
ordinary binary basis minimum in dimension `(2s+1)(2m+1)`, plus four flats. -/
theorem binary_field_upper (m s : ℕ) (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (ord : Fintype.card F=2^(2*m+1)) :
    ∃ P : Finset (Space F (Fin s → F)), AllLines P ∧
      P.card ≤ oddMinimum (index m s)+4*(Fintype.card F)^s := by
  classical
  let Y := Fin s → F
  let B := F × Y × Y
  have yord : Fintype.card Y=(Fintype.card F)^s := by simp [Y,Fintype.card_pi]
  have same : Fintype.card (Cube (2*index m s+1))=Fintype.card B := by
    rw [cube_card]
    simp only [B,Fintype.card_prod,yord,ord,←pow_mul,←pow_add]
    congr 1
    unfold index
    ring
  obtain ⟨e⟩ := elementary_equiv cube_two (fun x : B => by
    ext <;> exact CharTwo.add_self_eq_zero _) same
  obtain ⟨S,hS,cs⟩ := exists_minimum false (show 1 ≤ Fintype.card (Cube (2*index m s+1)) from Fintype.card_pos)
  have cover (z : B) : ∃ x∈S.map e.toEmbedding, ∃ y∈S.map e.toEmbedding, x+y=z := by
    obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp (hS (e.symm z))
    obtain ⟨hx,hy,he⟩ := mem_pairs.mp hxy
    change x+y=e.symm z at he
    exact ⟨_,mem_map.mpr ⟨x,hx,rfl⟩,_,mem_map.mpr ⟨y,hy,rfl⟩,by change e x+e y=z; rw [←e.map_add,he,e.apply_symm_apply]⟩
  obtain ⟨P,card,cov⟩ := graph_with_patch _ cover
  rw [card_map,cs,yord] at card
  exact ⟨P,cov,card⟩

#print axioms binary_field_upper
end Green33EvenSpaceParabola
