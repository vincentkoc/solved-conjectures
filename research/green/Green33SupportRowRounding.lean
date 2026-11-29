import Green33CenteredRowEnergy
import Green33SupportMaskPerturbation

/-! A small support deficit rounds one weighted row to a full reflection
and all other rows to the same integer. All constants are independent of
the cyclic order. -/
namespace Green33SupportStability
open Finset Green33SupportProfile
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem close_rows (S:Finset G) (w:G→ℝ) (g:ℝ)
    (zero:(∑ x,(w x-bit S x))=0) (variance:(∑ x,(w x-bit S x)^2)≤g)
    (width:1 ≤ min S.card Sᶜ.card) (small:25*(min S.card Sᶜ.card:ℕ)*g<1) (z:G) :
    |row w z-((reflectedRow S z).card:ℝ)|<11/25 := by
  let e:=fun x=>w x-bit S x
  let V:=∑ x,e x^2
  let r:ℝ:=(min S.card Sᶜ.card:ℕ)
  have vp:0≤V:=sum_nonneg (fun _ _=>sq_nonneg _)
  have rp:1≤r:=by dsimp only [r];exact_mod_cast width
  have vg:V≤g:=variance
  change 25*r*g<1 at small
  have gsmall : g<1/25 := by nlinarith only [small,mul_le_mul_of_nonneg_right rp (vp.trans vg)]
  have sc:=mask_cross_square S e zero z
  change (cross (bit S) e z)^2≤r*V at sc
  have crossSmall:|cross (bit S) e z|<1/5 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1/5)).mp
    rw [sq_abs]
    nlinarith only [sc,mul_le_mul_of_nonneg_left vg (by linarith : 0≤r),small]
  have sqbound:=(cross_square e e z)
  have quad:|cross e e z|≤V := by
    apply (sq_le_sq₀ (abs_nonneg _) vp).mp
    rw [sq_abs,sq V]
    exact sqbound
  have id:=row_perturbation S w z
  change row w z=_+2*cross (bit S) e z+cross e e z at id
  obtain ⟨left,right⟩:=abs_lt.mp crossSmall
  obtain ⟨low,high⟩:=abs_le.mp quad
  rw [abs_lt]
  constructor <;> linarith only [id,left,right,low,high,vg,gsmall]

theorem rounded_pattern [Nontrivial G] (S:Finset G) (w:G→ℝ) (t:ℝ)
    (onS:∀ x∉S,w x=0) (mass:(∑ x,w x)=(S.card:ℝ)) (floor:∀ z,t≤row w z)
    (width:1 ≤ min S.card Sᶜ.card)
    (small:25*(min S.card Sᶜ.card:ℕ)*((S.card:ℝ)*(S.card-1)-((Fintype.card G:ℝ)-1)*t)<1) :
    ∃ c:G, ∃ L:ℕ, (reflectedRow S c).card=S.card ∧ ∀ z,z≠c → (reflectedRow S z).card=L := by
  let s:ℝ:=S.card
  let m:ℝ:=Fintype.card G
  let g:=s*(s-1)-(m-1)*t
  let V:=∑ x,(w x-bit S x)^2
  let Q:=∑ x,w x^2
  obtain ⟨zero,q⟩:=residual_moments S w onS mass
  have vp:0≤V:=sum_nonneg (fun _ _=>sq_nonneg _)
  change V=Q-s at q
  have distinct:=distinct_mass w t floor
  rw [mass] at distinct
  change (m-1)*t+Q ≤ s^2 at distinct
  have vg:V≤g := by dsimp only [g];nlinarith only [distinct,q]
  have width':(1:ℝ)≤(min S.card Sᶜ.card:ℕ) := by exact_mod_cast width
  change 25*(min S.card Sᶜ.card:ℕ)*g<1 at small
  have gsmall:g<1/25 := by nlinarith only [small,mul_le_mul_of_nonneg_right width' (vp.trans vg)]
  have near:=close_rows S w g zero vg width small
  obtain ⟨c,rest⟩:=concentrated_surplus w t floor
  rw [mass] at rest
  let R:=∑ z∈(univ:Finset G).erase c,surplus w t z
  change R≤2*(s^2-(m-1)*t-Q) at rest
  have restBound:R≤2*g := by dsimp only [g];nlinarith only [rest,q,vp]
  have parts:=sum_erase_add (univ:Finset G) (surplus w t) (mem_univ c)
  rw [surplus_mass,mass] at parts
  change R+(row w c-t)=s^2-m*t at parts
  have big:s≤row w c+2*g := by dsimp only [g];nlinarith only [parts,rest,q,vp,distinct]
  have cr:(reflectedRow S c).card=S.card := by
    have lt : (S.card:ℝ)<((reflectedRow S c).card:ℝ)+1 := by
      change s<_
      linarith only [big,(abs_lt.mp (near c)).2,gsmall]
    have high : S.card<(reflectedRow S c).card+1 := by exact_mod_cast lt
    have low : (reflectedRow S c).card≤S.card := card_le_card (filter_subset ..)
    omega
  have upper (z:G) (nz:z≠c) : row w z≤t+2*g := by
    have h : surplus w t z≤R := single_le_sum (f:=surplus w t)
      (fun x _=>sub_nonneg.mpr (floor x)) (mem_erase.mpr ⟨nz,mem_univ _⟩)
    dsimp only [surplus] at h
    linarith
  have cardLe (x y:G) (xn:x≠c) (yn:y≠c) : (reflectedRow S x).card≤(reflectedRow S y).card := by
    have small' : ((reflectedRow S x).card:ℝ)<((reflectedRow S y).card:ℝ)+1 := by
      linarith only [(abs_lt.mp (near x)).1,(abs_lt.mp (near y)).2,upper x xn,floor y,gsmall]
    have h : (reflectedRow S x).card<(reflectedRow S y).card+1 := by exact_mod_cast small'
    omega
  obtain ⟨a,ne⟩:=exists_ne c
  exact ⟨c,(reflectedRow S a).card,cr,fun z nz=>le_antisymm (cardLe z a nz ne) (cardLe a z ne nz)⟩

#print axioms close_rows
#print axioms rounded_pattern
end Green33SupportStability
