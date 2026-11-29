import Erdos722PrescribedDirectionTables
import Erdos722FullVectorSlopeEdits

/-! # Single-colour line and plane tests on affine translates -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open FourSymbolTranslations (symbolDirection)
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem pair_colour_table {c : Fibre} (hc : c≠0) (j k : Fin 4) (ne : j≠k) :
    ∃ q : Quasigroup,∀ v : Word,Period q v ↔ dot c (coordinate j v+coordinate k v)=0 := by
  obtain ⟨i,test⟩ := pair_codes j k ne
  obtain ⟨w,nz,kernel⟩ := (show ∀ c : Fibre,c≠0 → ∃ w : Fibre,w≠0 ∧
    ∀ a : Fibre,(a=0 ∨ a=w) ↔ dot c a=0 by decide +kernel) c hc
  let t := symbolDirection w
  have nt : t≠0 := fun h => nz (symbolDirection.injective (h.trans FourSymbolTranslations.symbol_direction_zero.symm))
  have valid : lineKernel i t∈allowedPeriods := mem_union_right _ (mem_image.mpr
    ⟨(i,t),mem_product.mpr ⟨mem_univ _,mem_erase.mpr ⟨nt,mem_univ _⟩⟩,rfl⟩)
  obtain ⟨q,diag,eq⟩ := realize_periods valid
  refine ⟨q,fun v => ?_⟩
  rw [word_period_iff q diag,eq]
  simp only [lineKernel,mem_filter,mem_univ,true_and,test,←coord_code,←symbol_xor,t,
    ←FourSymbolTranslations.symbol_direction_zero,Equiv.apply_eq_iff_eq,kernel]

theorem block_line_table (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : Block d)
    {x : Cube d} (hx : x∈directionsOf B) (nx : x≠0) {c : Fibre} (hc : c≠0) :
    ∃ q : Quasigroup,∀ v,Period q (restriction B v) ↔ slope c v x=0 := by
  obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp ab
  obtain ⟨j,ej⟩ := (siteOrder d B).surjective ⟨a,ha⟩
  obtain ⟨k,ek⟩ := (siteOrder d B).surjective ⟨b,hb⟩
  have nej : j≠k := by
    rintro rfl
    have eq : a=b := congrArg Subtype.val (ej.symm.trans ek)
    apply nx
    rw [eq]
    funext i
    exact (show ∀ t : ZMod 2,t+t=0 by decide) _
  obtain ⟨q,ok⟩ := pair_colour_table hc j k nej
  exact ⟨q,fun v => by rw [ok,block_coordinates hd g u,block_coordinates hd g u,ej,ek,←delta_add,colour_delta]⟩

theorem affine_colours (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : Block d)
    (c : Fibre) (v : Datum d) :
    (∀ i,dot c (restriction B v i)=dot c (restriction B v 0)) ↔
      ∀ x∈directionsOf B,slope c v x=0 := by
  have delta (a b : Cube d) : slope c v (a+b)=0 ↔ dot c (evalAt a v)=dot c (evalAt b v) := by
    rw [←colour_delta,delta_add]
    change dotHom c (_+_) = 0 ↔ _
    rw [map_add]
    exact (show ∀ s t : ZMod 2,s+t=0 ↔ s=t by decide) _ _
  let val (j : Fin 4) := dot c (evalAt (siteOrder d B j).val v)
  have read (i : Fin 3) : val i.castSucc=dot c (restriction B v i) := rfl
  constructor
  · intro low x hx
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    obtain ⟨j,ej⟩ := (siteOrder d B).surjective ⟨a,ha⟩
    obtain ⟨k,ek⟩ := (siteOrder d B).surjective ⟨b,hb⟩
    have sum : ∑ j,val j=0 := by
      have m := congrArg (dotHom c) (read_sum_zero ((field_range g u hd _).mpr ⟨v,rfl⟩) B)
      simpa [val,map_sum,readBlock,field,evalAt,dotHom,dot] using m
    have h₁ : val 1=val 0 := low 1
    have h₂ : val 2=val 0 := low 2
    rw [Fin.sum_univ_four,h₁,h₂] at sum
    have h₃ := (show ∀ s t : ZMod 2,s+s+s+t=0 → t=s by decide) _ _ sum
    have all (l : Fin 4) : val l=val 0 := by fin_cases l <;> first | rfl | exact h₁ | exact h₂ | exact h₃
    apply (delta a b).2
    simpa only [val,ej,ek] using (all j).trans (all k).symm
  · intro h i
    let a := (siteOrder d B i.castSucc).val
    let b := (siteOrder d B 0).val
    have mem : a+b∈directionsOf B := mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨(siteOrder d B i.castSucc).prop,(siteOrder d B 0).prop⟩,rfl⟩
    exact (delta a b).1 (h _ mem)

#print axioms block_line_table
#print axioms affine_colours
end
end Erdos722.DiagonalPeriods
