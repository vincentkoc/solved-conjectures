import Erdos722ExactLocalPlanePeriods
import Erdos722BinaryPeriodCharacters

/-! # Binary coordinates for the 64 characters of a three-input four-point word -/
namespace Erdos722.PlaneSpectrum
open FourPoint IndexTwoMotions LatinFillings
abbrev CharCode := Fin 64

def unpackDigit (n : ℕ) : Fibre := (if n.testBit 0 then 1 else 0,if n.testBit 1 then 1 else 0)
def unpack (m : CharCode) (j : Fin 3) : Fibre := unpackDigit (m.val >>> (2*j.val))
def digit (u : Fibre) : ℕ := u.1.val+2*u.2.val
def number (w : Word) := digit (w 0)+4*digit (w 1)+16*digit (w 2)

theorem number_unpack : ∀ m : CharCode,number (unpack m)=m.val := by decide +kernel
theorem number_bound : ∀ w : Word,number w<64 := by decide +kernel

def pack (w : Word) : CharCode := ⟨number w,number_bound w⟩

theorem unpack_pack : ∀ w : Word,unpack (pack w)=w := by decide +kernel
theorem pack_unpack (m : CharCode) : pack (unpack m)=m := Fin.ext (number_unpack m)

def matrix (a b : CharCode) := (form (unpack a)).prod (form (unpack b))

def coefficient (a b : CharCode) (j : Fin 3) (w : Fibre) : Fibre :=
  (dot (unpack a j) w,dot (unpack b j) w)
theorem matrix_single (a b : CharCode) (j : Fin 3) (w : Fibre) :
    matrix a b (Pi.single j w)=coefficient a b j w := by
  change (form (unpack a) (Pi.single j w),form (unpack b) (Pi.single j w))=_
  rw [form_single,form_single]
  rfl

def columnHom (u v : Fibre) : Fibre →+ Fibre :=
  ⟨⟨columns u v,by simp [columns]⟩,columns_add u v⟩

theorem injective_columns : ∀ u v : Fibre,Function.Injective (columns u v) ↔ u≠0 ∧ v≠0 ∧ u≠v := by decide +kernel

def AffineOK (a b : CharCode) : Prop := ∃ u v : Fibre,u≠0 ∧ v≠0 ∧ u≠v ∧
  ∀ (j : Fin 3) (w : Fibre),columns u v (coefficient a b j w)=w → w=0

def CommonOK (a b : CharCode) : Prop := ∃ w : Fibre,w≠0 ∧ ∀ j : Fin 3,coefficient a b j w=0

theorem cut_codes (a b : CharCode) : LocalCut (matrix a b) ↔ AffineOK a b ∨ CommonOK a b := by
  constructor
  · rintro (⟨L,inj,ax⟩|⟨w,nz,blind⟩)
    · left
      have ok : Function.Injective (columns (L (1,0)) (L (0,1))) := by
        simpa only [←funext (map_columns L)] using inj
      obtain ⟨x,y,diff⟩ := (injective_columns ..).mp ok
      refine ⟨_,_,x,y,diff,fun j w eq => ax j w ?_⟩
      rwa [matrix_single,map_columns]
    · exact Or.inr ⟨w,nz,fun j => (matrix_single a b j w) ▸ blind j⟩
  · rintro (⟨u,v,un,vn,ne,axis⟩|⟨w,wn,blind⟩)
    · exact Or.inl ⟨columnHom u v,(injective_columns u v).mpr ⟨un,vn,ne⟩,fun j w h => axis j w (by change columns u v (matrix a b (Pi.single j w))=w at h; rwa [matrix_single] at h)⟩
    · exact Or.inr ⟨w,wn,fun j => (matrix_single a b j w).trans (blind j)⟩

#print axioms unpack_pack
#print axioms cut_codes
end Erdos722.PlaneSpectrum
