import Green39CatalogueTails

/-! # Fixed translate templates on a uniform finite-group slice -/

open Finset Real Green39ForbiddenPairExtensions Green39IndependentSliceProbability
open Green39SliceExtensions Green39BurntgogiSlice
open scoped Classical Pointwise

namespace Green39FixedTemplateMeans

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def holes (B A : Finset G) : ℝ := ((A+B)ᶜ.card:ℝ)

private theorem miss (B : Finset G) (x : G) {k : ℕ} (room : k+B.card<Fintype.card G) :
    exp (-(k*B.card:ℝ)/(Fintype.card G-k-B.card)) ≤ chance (fun A => x∉A+B) k := by
  classical
  let L := B.image (fun b => x-b)
  have lc : L.card=B.card := card_image_of_injective _ (by intro a b h;simpa using h)
  have event : (fun A => x∉A+B) = safe L (fun _ => ∅) := by
    funext A
    apply propext
    constructor
    · intro hx
      refine ⟨disjoint_left.mpr ?_,by simp⟩
      intro a ha hL
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hL
      exact hx (mem_add.mpr ⟨x-b,ha,b,hb,sub_add_cancel ..⟩)
    · rintro ⟨avoid,_⟩ hit
      obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
      apply (disjoint_left.mp avoid) ha (mem_image.mpr ⟨b,hb,?_⟩)
      rw [←eq];abel
  have lower := probability_lower L (fun _ => ∅) 0 k (by simp) (by simp) (by simpa [lc] using room)
  rw [event]
  simpa only [lc,Nat.cast_zero,mul_zero,add_zero,sub_zero] using lower

theorem mean_bound (B : Finset G) {k : ℕ} (room : k+B.card<Fintype.card G) :
    Fintype.card G*exp (-(k*B.card:ℝ)/(Fintype.card G-k-B.card)) ≤
      sliceMean univ k (holes B) := by
  classical
  let X := (univ : Finset G).powersetCard k
  let r := fun (A : Finset G) (x : G) => x∉A+B
  have above (A : Finset G) : univ.bipartiteAbove r A = (A+B)ᶜ := by
    ext x; simp [bipartiteAbove,r]
  have below (x : G) : X.bipartiteBelow r x = good (fun A => x∉A+B) k := by
    ext A; simp [bipartiteBelow,X,r]
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=X) (t:=univ) r
  simp only [above,below] at count
  calc
    _ = ∑ _x : G, exp (-(k*B.card:ℝ)/(Fintype.card G-k-B.card)) := by simp
    _ ≤ ∑ x : G, chance (fun A => x∉A+B) k := sum_le_sum fun x _ => miss B x room
    _ = _ := by
      unfold sliceMean mean holes chance
      rw [←sum_div,card_powersetCard,card_univ]
      congr 1
      exact_mod_cast count.symm

#print axioms mean_bound

end Green39FixedTemplateMeans
