import ThetaReciprocalPairFibres

/-! Counting collisions modulo a common period by exact rational reciprocal-pair fibres. -/
namespace Arxiv.«2501.03234».ThetaHorizontalCollisions
open Finset ThetaReciprocalPairFibres
noncomputable section

def freq (L j d : ℕ) := j*(L/(4*d))
def total (L j : ℕ) (v : ℕ×ℕ) := freq L j v.1+freq L j v.2

theorem clear {L j d : ℕ} (hd : 4*d∣L) : freq L j d*(4*d)=j*L := by
  rw [freq,mul_assoc,Nat.div_mul_cancel hd]

theorem pair_clear {L j x y : ℕ} (hx : 4*x∣L) (hy : 4*y∣L) :
    total L j (x,y)*(4*x*y)=j*L*(x+y) := by
  unfold total
  change (freq L j x+freq L j y)*(4*x*y)=_
  linear_combination y*clear (j:=j) hx + x*clear (j:=j) hy

theorem exact_collision {L j x y a b : ℕ} (hL : 0<L) (hj : 0<j) (hx : 4*x∣L) (hy : 4*y∣L)
    (ha : 4*a∣L) (hb : 4*b∣L) (h : total L j (x,y)=total L j (a,b)) :
    (a+b)*x*y=(a*b)*(x+y) := by
  have A := pair_clear (j:=j) hx hy
  have B := pair_clear (j:=j) ha hb
  rw [←h] at B
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hj hL)
  linear_combination (a*b)*A-(x*y)*B

def cyclic (s : Finset ℕ) (L j z : ℕ) := (s ×ˢ s).filter fun v => total L j v % L=z

theorem cyclic_bound {s : Finset ℕ} {L j z K V : ℕ} (hL : 0<L) (hj : 0<j)
    (hs : ∀ d∈s,0<d) (hd : ∀ d∈s,4*d∣L)
    (hK : ∀ v∈s ×ˢ s,total L j v/L<K)
    (hV : ∀ x∈s,∀ y∈s,((x*y)^2).divisors.card≤V) : (cyclic s L j z).card≤V*K := by
  let S := cyclic s L j z
  let f (v : ℕ×ℕ) := total L j v/L
  have hm (v : ℕ×ℕ) (hv : v∈S) : f v∈range K := mem_range.mpr (hK v (mem_filter.mp hv).1)
  have H := card_le_mul_card_image_of_maps_to (s:=S) (f:=f) hm V
  rw [card_range] at H
  apply H
  intro k _
  let B := S.filter fun v => f v=k
  by_cases hB : B.Nonempty
  · obtain ⟨⟨a,b⟩,hab⟩ := hB
    obtain ⟨hz,hk⟩ := mem_filter.mp hab
    obtain ⟨hs',hz'⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hs'
    have hsub : B⊆representations s (a+b) (a*b) := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨hxy,hv⟩ := mem_filter.mp hxy
      obtain ⟨hp,hz''⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      apply mem_filter.mpr ⟨hp,?_⟩
      apply exact_collision hL hj (hd x hx) (hd y hy) (hd a ha) (hd b hb)
      have he : total L j (x,y)/L=total L j (a,b)/L := hv.trans hk.symm
      have hmod : total L j (x,y)%L=total L j (a,b)%L := hz''.trans hz'.symm
      have h := Nat.mod_add_div (total L j (x,y)) L
      rw [he,hmod,Nat.mod_add_div] at h
      exact h.symm
    exact (card_le_card hsub).trans ((ThetaReciprocalPairFibres.card s hs (by have := hs a ha;omega)
      (Nat.mul_pos (hs a ha) (hs b hb))).trans (hV a ha b hb))
  · rw [show S.filter (fun v => f v=k)=∅ from not_nonempty_iff_eq_empty.mp hB]
    simp

#print axioms exact_collision
#print axioms cyclic_bound
end
end Arxiv.«2501.03234».ThetaHorizontalCollisions
