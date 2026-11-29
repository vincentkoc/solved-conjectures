import Green33AffineSecantDirections

/-! Affine coordinate changes relabel actual projective slopes bijectively. -/

open Finset
open scoped Classical

namespace Green33AffineSecants

variable {F : Type*} [Field F]

private def cross (a b c d : F×F) :=
  (a.1-b.1)*(c.2-d.2)-(a.2-b.2)*(c.1-d.1)

theorem slope_eq_iff {a b c d : F×F} (ab : a≠b) (cd : c≠d) :
    slope a b=slope c d ↔ cross a b c d=0 := by
  classical
  by_cases x : a.1=b.1
  · have y : a.2≠b.2 := fun e => ab (Prod.ext x e)
    by_cases z : c.1=d.1 <;> simp [slope,cross,x,z,sub_ne_zero.mpr y,sub_eq_zero]
  by_cases z : c.1=d.1
  · have w : c.2≠d.2 := fun e => cd (Prod.ext z e)
    simp [slope,cross,x,z,sub_eq_zero,w]
  simp only [slope,if_neg x,if_neg z,Option.some.injEq,
    div_eq_div_iff (sub_ne_zero.mpr x) (sub_ne_zero.mpr z),cross,sub_eq_zero]
  constructor <;> intro h <;> linear_combination -h

/-- Matrix and translation coordinates of an invertible affine map. -/
structure Frame (F : Type*) [Field F] where
  a : F
  b : F
  c : F
  d : F
  x : F
  y : F
  invertible : a*d-b*c≠0

def Frame.act (M : Frame F) (v : F×F) : F×F :=
  (M.a*v.1+M.b*v.2+M.x,M.c*v.1+M.d*v.2+M.y)

theorem Frame.injective (M : Frame F) : Function.Injective M.act := by
  intro v w h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  simp only [Frame.act] at x y
  apply Prod.ext
  · apply mul_left_cancel₀ M.invertible
    linear_combination M.d*x-M.b*y
  · apply mul_left_cancel₀ M.invertible
    linear_combination M.a*y-M.c*x

theorem Frame.same_slope (M : Frame F) {v w s t : F×F} (vw : v≠w) (st : s≠t) :
    slope (M.act v) (M.act w)=slope (M.act s) (M.act t) ↔ slope v w=slope s t := by
  rw [slope_eq_iff (M.injective.ne vw) (M.injective.ne st),slope_eq_iff vw st]
  have eq : cross (M.act v) (M.act w) (M.act s) (M.act t)=
      (M.a*M.d-M.b*M.c)*cross v w s t := by simp only [cross,Frame.act]; ring
  rw [eq,mul_eq_zero,or_iff_right M.invertible]

def ray : Option F → F×F
  | none => (0,1)
  | some u => (1,u)

private theorem ray_ne (m : Option F) : ray m≠0 := by cases m <;> simp [ray]

private theorem ray_slope (m : Option F) : slope (ray m) 0=m := by
  cases m <;> simp [slope,ray]

noncomputable def Frame.relabel (M : Frame F) (m : Option F) : Option F :=
  slope (M.act (ray m)) (M.act 0)

theorem Frame.relabel_slope (M : Frame F) {v w : F×F} (ne : v≠w) :
    M.relabel (slope v w)=slope (M.act v) (M.act w) :=
  (M.same_slope (ray_ne _) ne).mpr (ray_slope _)

theorem Frame.relabel_injective (M : Frame F) : Function.Injective M.relabel := by
  intro s t h
  have eq := (M.same_slope (ray_ne s) (ray_ne t)).mp h
  simpa only [ray_slope] using eq

theorem Frame.direction_card (M : Frame F) (P : Finset (F×F)) :
    (directions (P.image M.act)).card=(directions P).card := by
  classical
  have eq : directions (P.image M.act)=(directions P).image M.relabel := by
    ext m
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,ne,rfl⟩ := mem_directions.mp h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      have n : v≠w := fun e => ne (congrArg _ e)
      exact mem_image.mpr ⟨_,mem_directions.mpr ⟨v,hv,w,hw,n,rfl⟩,M.relabel_slope n⟩
    · intro h
      obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      obtain ⟨v,hv,w,hw,ne,rfl⟩ := mem_directions.mp hr
      exact mem_directions.mpr ⟨_,mem_image_of_mem _ hv,_,mem_image_of_mem _ hw,
        M.injective.ne ne,(M.relabel_slope ne).symm⟩
  rw [eq,card_image_of_injective _ M.relabel_injective]

end Green33AffineSecants

#print axioms Green33AffineSecants.Frame.same_slope
#print axioms Green33AffineSecants.Frame.relabel_slope
#print axioms Green33AffineSecants.Frame.direction_card
