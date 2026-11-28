import Erdos478JointSpacingDensity
import Erdos478WindowImageCard
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # Exact image sizes in every short window at a separated prime -/
namespace Erdos478.PrimeSpacing
open Finset Real LocalSpacing
open scoped Classical
noncomputable section

def spacingSpan (c : ℝ) (p : ℕ) := Nat.nthRoot 5 (logCut c p)

theorem span_pow_le (c : ℝ) (p : ℕ) : (spacingSpan c p)^5≤logCut c p :=
  Nat.pow_nthRoot_le (Or.inl (by decide))

private theorem unique_ordered {p a H i j u v : ℕ} {c : ℝ} (hp : p.Prime) (sep : Separated c p)
    (start : 1≤a) (top : a+H<p) (span : H≤spacingSpan c p)
    (x : Repetition p a H i j) (y : Repetition p a H u v) (order : i≤u) : (i,j)=(u,v) := by
  by_contra ne
  obtain ⟨ai,ij,jh,x⟩ := x
  obtain ⟨au,uv,vh,y⟩ := y
  have c₁ : Collision p i (j-i) := by
    refine ⟨by omega,by omega,by omega,?_⟩
    rwa [show i+(j-i)=j by omega]
  have c₂ : Collision p u (v-u) := by
    refine ⟨by omega,by omega,by omega,?_⟩
    rwa [show u+(v-u)=v by omega]
  have diff : (i,j-i)≠(u,v-u) := by
    intro eq
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    exact ne (Prod.ext l (by omega))
  have small : pairWeight (j-i) (v-u) (u-i)≤H^5 := calc
    _≤(H*H)^2*H := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul
      (by omega : j-i≤H) (by omega : v-u≤H)) 2) (by omega)
    _=_ := by ring
  exact (separated_iff hp c).mp sep ⟨i,u,j-i,v-u,c₁,c₂,order,diff,
    small.trans ((Nat.pow_le_pow_left span 5).trans (span_pow_le c p))⟩

theorem unique_pair {p a H i j u v : ℕ} {c : ℝ} (hp : p.Prime) (sep : Separated c p)
    (start : 1≤a) (top : a+H<p) (span : H≤spacingSpan c p)
    (x : Repetition p a H i j) (y : Repetition p a H u v) : (i,j)=(u,v) := by
  rcases le_total i u with h|h
  · exact unique_ordered hp sep start top span x y h
  · exact (unique_ordered hp sep start top span y x h).symm

private theorem image_card_one_pair (s : Finset ℕ) (f : ℕ → ℕ) {i j : ℕ} (hi : i∈s) (hj : j∈s)
    (lt : i<j) (eq : f i=f j) (only : ∀ x∈s, ∀ y∈s, x<y → f x=f y → (x,y)=(i,j)) :
    (s.image f).card=s.card-1 := by
  have image : s.image f=(s.erase j).image f := by
    apply Subset.antisymm _ (image_subset_image (erase_subset ..))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x=j
    · subst x;exact mem_image.mpr ⟨i,mem_erase.mpr ⟨lt.ne,hi⟩,eq⟩
    · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨h,hx⟩,rfl⟩
  rw [image,card_image_of_injOn,card_erase_of_mem hj]
  intro x hx y hy h
  have xx := mem_erase.mp hx
  have yy := mem_erase.mp hy
  rcases lt_trichotomy x y with xy|xy|xy
  · exact (yy.1 (Prod.mk.inj (only x xx.2 y yy.2 xy h)).2).elim
  · exact xy
  · exact (xx.1 (Prod.mk.inj (only y yy.2 x xx.2 xy h.symm)).2).elim

/-- The only possible loss in any valid window up to this span is precisely one,
and it occurs exactly when the window actually contains a collision. -/
theorem all_windows_exact {p : ℕ} {c : ℝ} (hp : p.Prime) (sep : Separated c p)
    {a H : ℕ} (start : 1≤a) (top : a+H<p) (span : H≤spacingSpan c p) :
    (windowValues p a H).card=if _ : hasRepetition p a H then H else H+1 := by
  let s := Icc a (a+H)
  have size : s.card=H+1 := by simp [s,Nat.card_Icc];omega
  by_cases hit : hasRepetition p a H
  · rw [dif_pos hit]
    obtain ⟨i,j,hi,lt,hj,h⟩ := hit
    have im := image_card_one_pair s (fun x => x.factorial%p) (i:=i) (j:=j)
      (mem_Icc.mpr ⟨hi,by omega⟩) (mem_Icc.mpr ⟨by omega,hj⟩) lt h
      (fun x hx y hy xy he => unique_pair hp sep start top span
        ⟨(mem_Icc.mp hx).1,xy,(mem_Icc.mp hy).2,he⟩ ⟨hi,lt,hj,h⟩)
    rw [size] at im
    exact im
  · rw [dif_neg hit,windowValues,card_image_of_injOn]
    · exact size
    · intro x hx y hy eq
      rcases lt_trichotomy x y with xy|xy|xy
      · exact (hit ⟨x,y,(mem_Icc.mp hx).1,xy,(mem_Icc.mp hy).2,eq⟩).elim
      · exact xy
      · exact (hit ⟨y,x,(mem_Icc.mp hy).1,xy,(mem_Icc.mp hx).2,eq.symm⟩).elim

#print axioms spacingSpan
#print axioms span_pow_le
#print axioms unique_pair
#print axioms all_windows_exact
end
end Erdos478.PrimeSpacing
