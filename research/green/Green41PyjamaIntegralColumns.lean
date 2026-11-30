import Green41PyjamaPhaseRows

/-! # The three column identities at half-width two sevenths -/

namespace Green41PyjamaIntegralColumns

open Finset Green41PyjamaPhaseRows

theorem oriented_bound {s t : ℤ} (hs : s=1 ∨ s = -1) {p : Fin 3 → ℝ}
    (h : Row t p) (j : Fin 3) : (s:ℝ)*p j < (s*t:ℤ)/3+(2/21:ℝ) := by
  obtain ⟨ht,_,hp⟩ := h
  specialize hp j
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num at hp ⊢ <;> linarith

theorem impossible {r s t : ℤ} {a b c : Fin 3 → ℝ} (ha : Row r a) (hb : Row s b) (hc : Row t c)
    (columns : ∀ j, ∃ m : ℤ, (m:ℝ)=3*(b j+c j)-2*a j) : False := by
  choose m hm using columns
  have square : (r:ℝ)*(r:ℝ)=1 := by rcases ha.1 with h|h <;> simp [h]
  have step (j) : r*m j ≤ r*s+r*t-1 := by
    have bnd := oriented_bound ha.1 hb j
    have cnd := oriented_bound ha.1 hc j
    have small := (ha.2.2 j).1
    have strict : ((r*m j:ℤ):ℝ)<((r*s+r*t:ℤ):ℝ) := by
      push_cast at bnd cnd ⊢
      rw [hm]
      linarith only [bnd,cnd,small]
    exact Int.le_sub_one_of_lt (by exact_mod_cast strict)
  have err := Finset.sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => step j)
  have err' : ∑ j, ((r*m j:ℤ):ℝ) ≤ 3*((r*s+r*t-1:ℤ):ℝ) := by
    exact_mod_cast (show ∑ j,r*m j ≤ 3*(r*s+r*t-1) by simpa [mul_sub] using err)
  have total : ∑ j,(m j:ℝ) = 3*((s:ℝ)+t)-2*r := by
    simp only [hm,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,ha.2.1,hb.2.1,hc.2.1]
  push_cast at err'
  rw [← Finset.mul_sum,total] at err'
  nlinarith

theorem hits (a b c : Fin 3 → ℝ) (ha : ∑ j,a j=0) (hb : ∑ j,b j=0) (hc : ∑ j,c j=0)
    (h : ∀ j, 3*(b j+c j)=2*a j) :
    ∃ j, Near (2/7) (a j) ∨ Near (2/7) (b j) ∨ Near (2/7) (c j) := by
  by_contra! miss
  obtain ⟨r,ka,ra⟩ := represent a ha (fun j => (miss j).1)
  obtain ⟨s,kb,rb⟩ := represent b hb (fun j => (miss j).2.1)
  obtain ⟨t,kc,rc⟩ := represent c hc (fun j => (miss j).2.2)
  apply impossible ra rb rc
  intro j
  refine ⟨2*ka j-3*(kb j+kc j),?_⟩
  push_cast
  linarith [h j]

end Green41PyjamaIntegralColumns

#print axioms Green41PyjamaIntegralColumns.hits
