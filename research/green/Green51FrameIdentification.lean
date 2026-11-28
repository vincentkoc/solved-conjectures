import Green51FrameRows

/-! # Identifying the final models with the extremizer catalogue -/

open Finset Green50Downsets Green51SystematicChecks Green51FrameMaps Green51FrameGrowth
open Green51TwentyCodeModels Green51TwentyOrbitClassification Green51TenDimensions
open Green51FrameRows
open scoped Classical Pointwise
namespace Green51FrameIdentification
set_option Elab.async false
local notation "F" => ZMod 2
local notation "V" => Cube 12

theorem model_sites (k : Fin 21) : sites (labels (extra k)) = labelSet k := by
  let l := units ++ extra k
  have size (k : Fin 21) : (units ++ extra k).length=20 := by decide +revert +kernel
  have len : l.length=20 := size k
  ext x
  change x∈(l.map (point 12)).toFinset ↔ x∈univ.image (site k)
  simp only [List.mem_toFinset,List.mem_map,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hw
    refine ⟨⟨i,by omega⟩,?_⟩
    change point 12 (l.getD i 0)=point 12 w
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,eq]
  · rintro ⟨i,rfl⟩
    have low : i.val<l.length := by rw [len]; exact i.isLt
    exact ⟨l[i.val],List.getElem_mem low,by
      change point 12 l[i.val]=point 12 (l.getD i.val 0)
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem low]⟩

theorem identifies (a : List ℕ) (k : Fin 21) (code : ℕ)
    (eq : imageOK (labels a) (labels (extra k)) (matrix (labels (extra k)) code)=true) :
    SameOrbit (sites (labels a)) (labelSet k) := by
  rw [←model_sites k]
  obtain ⟨g,t,h,_⟩ := certificate _ _ _ _ (of_decide_eq_true eq) (spanning _)
  exact ⟨g,t,h⟩

/-- Deleting the last coordinate unit leaves nineteen sites in a hyperplane. -/
theorem omitted : ∃ p,FlatAt (sites (labels [63,455,729,874,948,1259,1393])) p := by
  let a : List ℕ := [0,1,2,4,8,16,32,64,128,256,512,1024,63,455,729,874,948,1259,1393]
  have size : a.length=19 := by decide
  have low : a.all (· < 2048)=true := by decide
  have bound {m : ℕ} (h : m∈a) : m<2048 := of_decide_eq_true (List.all_eq_true.mp low m h)
  have nd : a.Nodup := by decide
  have unique : (a.map (point 12)).Nodup := nd.map_on (fun x hx y hy h =>
    decode_injective (by have := bound hx; omega) (by have := bound hy; omega) h)
  have card : (sites a).card=19 :=
    (List.toFinset_card_of_nodup unique).trans ((List.length_map ..).trans size)
  let L : V →ₗ[F] F := LinearMap.proj (11 : Fin 12)
  have non : L≠0 := by
    intro h
    have q := congrArg (fun f : V →ₗ[F] F => f (Pi.single (11:Fin 12) 1)) h
    simp [L] at q
  obtain ⟨p,h⟩ := Green51FlatSections.affine_of_hyperplane Green51NineteenLabels.nineteen_affine
    (sites a) card.ge L non 0 (by
      intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      have hb : r.testBit 11=false := Nat.testBit_eq_false_of_lt (bound hr)
      simp [L,point,hb])
  refine ⟨p,Green51FlatSections.flat_mono ?_ h⟩
  intro y hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  have sub : a⊆labels [63,455,729,874,948,1259,1393] := by decide
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,sub hr,rfl⟩)

end Green51FrameIdentification
#print axioms Green51FrameIdentification.identifies
#print axioms Green51FrameIdentification.omitted
