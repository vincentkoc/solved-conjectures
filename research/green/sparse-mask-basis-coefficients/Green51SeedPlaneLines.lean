import Green51PairedSlopeCoordinates
import Green33BinarySyndromeTransport

/-! # Lifting a binary additive basis to a system of complementary lines -/

open scoped Pointwise

open Finset Green33BinaryDirections
open scoped Classical Pointwise

namespace Green51MaskLift

variable {H K I : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
    [Field K] [DecidableEq K] [Fintype K] [Fintype I] [DecidableEq I]

def graph (m : K) : K →+ H × (K × K) where
  toFun x := (0,(x,m*x))
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

def point (lab : I → H) (s : I → K) (i : I) (x : K) : H × (K × K) :=
  (lab i,(x,s i*x))

def system (lab : I → H) (s : I → K) : Finset (H × (K × K)) :=
  (univ : Finset (I × K)).image (fun ix => point lab s ix.1 ix.2)

theorem in_system {lab : I → H} {s : I → K} (i : I) (x : K) :
    point lab s i x ∈ system lab s := mem_image.mpr ⟨(i,x),mem_univ _,rfl⟩

theorem size_system (lab : I → H) (s : I → K) :
    (system lab s).card ≤ Fintype.card I * Fintype.card K := by
  calc _ ≤ (univ : Finset (I × K)).card := card_image_le
       _ = _ := by rw [card_univ,Fintype.card_prod]

theorem seed_full (lab : I → H) (s : I ↪ K)
    (cover : ∀ h : H,∃ i j : I,i≠j ∧ lab i+lab j=h) :
    system lab s + system lab s = univ := by
  apply eq_univ_of_forall
  rintro ⟨h,z⟩
  obtain ⟨i,j,ne,top⟩ := cover h
  have diff : (some (s i) : Option K) ≠ some (s j) :=
    fun e => ne (s.injective (Option.some.inj e))
  obtain ⟨x,y,low⟩ := cross_arms diff z
  exact mem_add.mpr ⟨_,in_system i x,_,in_system j y,Prod.ext top low⟩

theorem separate_labels (two : ∀ h : H,h+h=0) (B : Finset H) (all : B+B=univ) :
    ∃ lab : (↥B ⊕ Bool) → H,∀ h : H,∃ i j,i≠j ∧ lab i+lab j=h := by
  let lab : (↥B ⊕ Bool) → H := Sum.elim (fun x => x.1) (fun _ => 0)
  refine ⟨lab,fun h => ?_⟩
  by_cases hz : h=0
  · exact ⟨Sum.inr true,Sum.inr false,fun e => Bool.noConfusion (Sum.inr.inj e),by simp [lab,hz]⟩
  have mem : h ∈ B+B := all ▸ mem_univ _
  obtain ⟨a,ha,b,hb,row⟩ := mem_add.mp mem
  have dif : a≠b := by rintro rfl;exact hz (row.symm.trans (two a))
  exact ⟨Sum.inl ⟨a,ha⟩,Sum.inl ⟨b,hb⟩,fun eq => dif (congrArg Subtype.val (Sum.inl.inj eq)),row⟩

theorem choose_slopes (two : ∀ h : H,h+h=0) (D : Finset (H × (K × K))) (zero : 0 ∉ D)
    (room : D.card+Fintype.card I ≤ Fintype.card K) :
    ∃ s : I ↪ K,∀ (lab : I → H) i x y,point lab s i x + point lab s i y ∉ D := by
  classical
  let bad := D.image fun z => z.2.2/z.2.1
  have count : Fintype.card I ≤ Fintype.card ↥(badᶜ) := by
    rw [Fintype.card_coe,card_compl]
    have bound : bad.card ≤ D.card := card_image_le
    omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le count
  let s : I ↪ K := pick.trans (Function.Embedding.subtype _)
  refine ⟨s,?_⟩
  intro lab i x y hz
  have clean : s i ∉ bad := mem_compl.mp (pick i).property
  have row : point lab s i x+point lab s i y=(0,(x+y,s i*(x+y))) := by
    exact Prod.ext (two _) (Prod.ext rfl (mul_add ..).symm)
  rw [row] at hz
  by_cases v : x+y=0
  · apply zero
    change (0,(0,0)) ∈ D
    simpa [v] using hz
  · apply clean
    refine mem_image.mpr ⟨_,hz,?_⟩
    change s i*(x+y)/(x+y)=s i
    exact mul_div_cancel_right₀ _ v

end Green51MaskLift

#print axioms Green51MaskLift.in_system
#print axioms Green51MaskLift.size_system
#print axioms Green51MaskLift.seed_full
#print axioms Green51MaskLift.separate_labels
#print axioms Green51MaskLift.choose_slopes
