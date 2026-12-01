import Mathlib
import FormalConjecturesForMathlib.Data.Set.Density

/-! Separated late translates give a uniform zero density estimate on all intervals. -/
namespace CunninghamChain.JonesDiscriminantRank
open Finset Filter
open scoped Classical Topology
noncomputable section

def spaced (E : Set ℕ) (G : ℕ) := ∀ M, ∀ᶠ j : ℕ in atTop,
  j ∈ E → ∀ d, G≤d → d≤M → j+d ∉ E

def hits (E : Set ℕ) (a N : ℕ) := (Ico a (a+N)).filter (fun j => j∈E)

theorem pack_interval {E : Set ℕ} {G K D : ℕ}
    (sep : ∀ j≥D, j∈E → ∀ d, G≤d → d≤K*G → j+d∉E) (a N : ℕ) :
    K*(hits E a N).card ≤ K*D+N+K*G := by
  let W := hits E a N
  let T := W.filter (fun j => D≤j)
  have small : W.card≤D+T.card := by
    have sub : W⊆range D ∪ T := by
      intro i hi
      by_cases h : i<D
      · exact mem_union_left _ (mem_range.mpr h)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,by omega⟩)
    simpa [Finset.card_range] using (card_le_card sub).trans (card_union_le _ _)
  let f (z : ℕ × ℕ) := z.1+z.2*G
  have avoid {x y i j : ℕ} (xm : x∈T) (ym : y∈T) (jm : j<K)
      (less : i<j) (eq : x+i*G=y+j*G) : False := by
    have iy : G≤(j-i)*G := by simpa using Nat.mul_le_mul_right G (show 1≤j-i by omega)
    have hi : (j-i)*G≤K*G := Nat.mul_le_mul_right G (by omega)
    have rel : y+(j-i)*G=x := by
      have p : (j-i)*G+i*G=j*G := by rw [←Nat.add_mul,Nat.sub_add_cancel less.le]
      omega
    have yy := mem_filter.mp ym
    have xx := mem_filter.mp xm
    have h := sep y yy.2 (mem_filter.mp yy.1).2 ((j-i)*G) iy hi
    exact h (rel ▸ (mem_filter.mp xx.1).2)
  have inj : Set.InjOn f (T ×ˢ range K : Finset (ℕ × ℕ)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    obtain ⟨xm,im⟩ := mem_product.mp hx
    obtain ⟨ym,jm⟩ := mem_product.mp hy
    change x+i*G=y+j*G at eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact (avoid xm ym (mem_range.mp jm) lt eq).elim
    · subst j;exact Prod.ext (Nat.add_right_cancel eq) rfl
    · exact (avoid ym xm (mem_range.mp im) gt eq.symm).elim
  have inrange (z : ℕ × ℕ) (mem : z ∈ T ×ˢ range K) : f z ∈ Ico a (a+N+K*G) := by
    obtain ⟨xm,jm⟩ := mem_product.mp mem
    have x := mem_Ico.mp (mem_filter.mp (mem_filter.mp xm).1).1
    have le : z.2*G≤K*G := Nat.mul_le_mul_right G (mem_range.mp jm).le
    apply mem_Ico.mpr
    change a≤z.1+z.2*G ∧ z.1+z.2*G<a+N+K*G
    omega
  have bound := card_le_card_of_injOn f inrange inj
  rw [card_product,card_range,Nat.card_Ico] at bound
  have h := Nat.mul_le_mul_left K small
  rw [Nat.mul_add,Nat.mul_comm K T.card] at h
  change K*W.card ≤ _
  omega

theorem uniform_sparse {E : Set ℕ} {G : ℕ} (sep : spaced E G) {ε : ℝ} (ep : 0<ε) :
    ∃ L : ℕ, ∀ N≥L, ∀ a, ((hits E a N).card:ℝ)/N<ε := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
  have kp : (0:ℝ)<K := lt_trans (by positivity : (0:ℝ)<2/ε) hK
  obtain ⟨D,cap⟩ := eventually_atTop.mp (sep (K*G))
  obtain ⟨L,hL⟩ := exists_nat_gt (2*((D:ℝ)+G)/ε)
  refine ⟨L+1,fun N hN a => ?_⟩
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have b := pack_interval (K:=K) cap a N
  have real : (K:ℝ)*(hits E a N).card ≤ K*D+N+K*G := by exact_mod_cast b
  have sk := (div_lt_iff₀ ep).mp hK
  have dn : 2*((D:ℝ)+G)<N*ε := (div_lt_iff₀ ep).mp (hL.trans_le (by exact_mod_cast (show L≤N by omega)))
  apply (div_lt_iff₀ np).mpr
  by_contra! contrary
  have rev := mul_le_mul_of_nonneg_left contrary kp.le
  have left := mul_lt_mul_of_pos_left dn kp
  have right := mul_lt_mul_of_pos_left sk np
  nlinarith only [real,left,right,rev]

#print axioms uniform_sparse
end
end CunninghamChain.JonesDiscriminantRank
