import Green51FrameExtension

/-! # Affine maps on twelve-bit labels -/

open Finset Green50Downsets Green51SystematicChecks Green51FrameGrowth
open Green51TwentyOrbitClassification
open scoped Classical Pointwise
namespace Green51FrameMaps
local notation "F" => ZMod 2
local notation "V" => Cube 12

abbrev Columns := List (Fin 12 × ℕ)

/-- Evaluate a binary matrix a column at a time. -/
def word : Columns → ℕ → ℕ
  | [],_ => 0
  | (j,r)::rs,v => if v.testBit j.val then r ^^^ word rs v else word rs v

private noncomputable def linear : Columns → V →ₗ[F] V
  | [] => 0
  | (j,r)::rs => (LinearMap.proj j : V →ₗ[F] F).smulRight (point 12 r) + linear rs

private theorem word_sound (cols : Columns) (v : ℕ) :
    point 12 (word cols v)=linear cols (point 12 v) := by
  induction cols with
  | nil => funext i; simp [word,linear,point]
  | cons c cs ih =>
    obtain ⟨j,r⟩ := c
    cases hb:v.testBit j.val <;>
      simp [word,linear,hb,Green51SystematicChecks.point_xor,ih,LinearMap.smulRight_apply,point]

def applyWord (t : ℕ) (cols : Columns) (v : ℕ) := word cols v ^^^ t

def sites (l : List ℕ) : Finset V := (l.map (point 12)).toFinset

private theorem map_sites {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (f : α → β) : (l.map f).toFinset=l.toFinset.image f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem frame_range (l : V →ₗ[F] V) (t : V) (A : Finset V)
    (full : frame⊆A.image (fun x => l x+t)) : Function.Surjective l := by
  have pre (i : Fin 13) : ∃ a∈A,l a+t=vertex i :=
    mem_image.mp (full (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  obtain ⟨a,_,ha⟩ := pre 0
  change l a+t=0 at ha
  have basis (i : Fin 12) : Pi.single i (1:F)∈l.range := by
    obtain ⟨b,_,hb⟩ := pre i.succ
    change l b+t=Pi.single i (1:F) at hb
    refine ⟨b-a,?_⟩
    rw [map_sub,←hb]
    have ht : -l a=t := by rw [eq_comm] at ha; exact (neg_eq_iff_add_eq_zero.mpr ha.symm)
    rw [sub_eq_add_neg,ht]
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←(Pi.basisFun F (Fin 12)).span_eq]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; rw [Pi.basisFun_apply]; exact basis i)

/-- A verified table image that covers the target frame makes the displayed
matrix invertible. The resulting affine map acts on every possible next label. -/
theorem certificate (a b : List ℕ) (t : ℕ) (cols : Columns)
    (eq : (a.map (applyWord t cols)).toFinset=b.toFinset) (full : frame⊆sites b) :
    ∃ (g : V ≃ₗ[F] V) (u : V),
      (sites a).image (fun x => g x+u)=sites b ∧
      ∀ x : ℕ, g (point 12 x)+u=point 12 (applyWord t cols x) := by
  let f (x:V) := linear cols x+point 12 t
  have val (x:ℕ) : f (point 12 x)=point 12 (applyWord t cols x) := by
    rw [applyWord,Green51SystematicChecks.point_xor,word_sound]
  have images : (sites a).image f=sites b := by
    change (a.map (point 12)).toFinset.image f=(b.map (point 12)).toFinset
    simp only [map_sites,image_image]
    rw [show f ∘ point 12=point 12 ∘ applyWord t cols from funext val]
    rw [←image_image]
    simpa only [map_sites] using congrArg (fun s : Finset ℕ => s.image (point 12)) eq
  have surj := frame_range (linear cols) (point 12 t) (sites a) (images ▸ full)
  exact ⟨LinearEquiv.ofBijective (linear cols) ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,
    point 12 t,images,val⟩

end Green51FrameMaps
#print axioms Green51FrameMaps.certificate
