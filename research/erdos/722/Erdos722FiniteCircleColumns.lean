import Erdos722QuadraticChartRows
import Erdos722TwistedChartRows

/-! Each occupied vertical column has at most two points. Consequently a
polynomial of degree at most half the field order which vanishes on the
occupied columns is zero. -/
namespace Erdos722.InversivePacking
open Finset Polynomial OvoidSections
open scoped Classical
variable {K : Type*} [Field K]

noncomputable def columns (B : Finset (Label K)) := B.eraseNone.image Prod.fst

omit [Field K] in
theorem mem_columns {B : Finset (Label K)} (x : K) :
    x∈columns B ↔ ∃ y,some (x,y)∈B := by
  constructor
  · rintro h
    obtain ⟨⟨a,y⟩,hy,e⟩ := mem_image.mp h
    subst x
    exact ⟨y,mem_eraseNone.mp hy⟩
  · rintro ⟨y,h⟩
    exact mem_image.mpr ⟨(x,y),mem_eraseNone.mpr h,rfl⟩

theorem count_columns {B : Finset (Label K)} (bf : none∉B) (l q : K → K)
    (eq : ∀ x y,some (x,y)∈B → y^2=l x*y+q x) : B.card≤2*(columns B).card := by
  classical
  rw [←card_eraseNone_of_not_mem bf]
  calc B.eraseNone.card = ∑ x∈columns B,(B.eraseNone.filter fun z ↦ z.1=x).card :=
         card_eq_sum_card_fiberwise (f:=Prod.fst) (fun z hz ↦ mem_image_of_mem _ hz)
       _ ≤ ∑ _x∈columns B,2 := sum_le_sum (fun x _ ↦
         quadratic_row (fun z h ↦ (mem_filter.mp h).2) (fun z h ↦ by
           obtain ⟨mem,hx⟩ := mem_filter.mp h
           simpa only [hx] using eq z.1 z.2 (mem_eraseNone.mp mem)))
       _ = _ := by simp [mul_comm]

theorem twist_quadratic (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) {y a b : K} (h : θ y=a*y+b) :
    y^2=(θ a*a)*y+(θ a*b+θ b) := by
  rw [←sq,h,map_add,map_mul,h]
  ring

theorem zero_on_columns {B : Finset (Label K)} {d : ℕ} (enough : d<(columns B).card)
    (P : K[X]) (deg : P.natDegree≤d) (vanish : ∀ x∈columns B,P.eval x=0) : P=0 := by
  by_contra nz
  have sub : columns B ⊆ P.roots.toFinset :=
    fun x hx ↦ Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (vanish x hx))
  have lim := (card_le_card sub).trans (P.roots.toFinset_card_le.trans (P.card_roots'.trans deg))
  omega

theorem affine_coefficients {B : Finset (Label K)} (size : 1<(columns B).card)
    {a b c d : K} (same : ∀ x∈columns B,a*x+b=c*x+d) : a=c ∧ b=d := by
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp size
  have q : (a-c)*(x-y)=0 := by linear_combination same x hx-same y hy
  have ac := sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right (sub_ne_zero.mpr ne))
  subst c
  exact ⟨rfl,add_left_cancel (same x hx)⟩

#print axioms columns
#print axioms mem_columns
#print axioms count_columns
#print axioms twist_quadratic
#print axioms zero_on_columns
#print axioms affine_coefficients
end Erdos722.InversivePacking
