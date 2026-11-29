import Erdos478AllFareyAnchors

/-! # A sharp two-point overlap for denominators two and four -/
namespace Erdos478.RisingOverlaps
open Finset AnchorQuotients RationalWindow
open scoped Classical
noncomputable section

theorem no_hit_above_height {p Q H : ℕ} (q : 0<Q) (h : 0<H) (large : (scale Q H)^2<p) :
    ¬Hit 1 0 p Q H := by
  rintro ⟨⟨u,v⟩,mem,dvd⟩
  obtain ⟨fu,fv,nz⟩ := mem_pairs.mp mem
  exact large.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd).trans (Label.det_bound q h fu fv))

theorem sharp_anchors {p : ℕ} [hp : Fact p.Prime] (large : 16<p) :
    ∃ a b : Anchor 1 0 p,a.q=2 ∧ b.q=4 ∧ a.t=1 ∧ b.t=3 ∧ a.s+4<p ∧ b.s+4<p := by
  have odd := hp.out.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have cases : p%4=1 ∨ p%4=3 := by omega
  have small : p%4<4 := Nat.mod_lt _ (by decide)
  have mp : 0<p%4 := by omega
  have cop : (p%4).Coprime 4 := by rcases cases with h|h <;> rw [h] <;> decide
  let a := fractionAnchor 1 2 (by decide) (by decide) (by omega : 2<p) (by decide)
  let b := fractionAnchor (p%4) 4 mp small (by omega : 4<p) cop
  have t : (p%4*p)%4=1 := by
    rw [Nat.mul_mod,Nat.mod_mod]
    rcases cases with h|h <;> rw [h]
  refine ⟨a,b,rfl,rfl,?_,?_,floor_valid (by decide : 1<2) (by omega : 2*4<p),floor_valid small large⟩
  · change 2-(1*p)%2=1
    rw [one_mul,odd]
  · change 4-(p%4*p)%4=3
    rw [t]

theorem sharp_two_at_good {p : ℕ} [Fact p.Prime] (large : 16<p) (good : ¬Hit 1 0 p 4 4) :
    ∃ a b : Anchor 1 0 p,∃ c e : ZMod p,
      a.q=2 ∧ b.q=4 ∧ c≠0 ∧ e≠0 ∧ a.s+4<p ∧ b.s+4<p ∧
      (window a c 1 4 ∩ window b e 1 4).card=2 ∧ (a.scaled 4 c ∩ b.scaled 4 e).card=2 := by
  obtain ⟨a,b,qa,qb,ta,tb,va,vb⟩ := sharp_anchors large
  have phaseA : phase a=1/2 := by rw [phase,qa,ta];norm_num
  have phaseB : phase b=3/4 := by rw [phase,qb,tb];norm_num
  have rat : (a.ordered 1 3).rational=(b.ordered 3 4).rational := by
    rw [Anchor.ordered,dif_pos (by decide : 1<3),Anchor.ordered,dif_pos (by decide : 3<4),
      rational_forward,rational_forward,phaseA,phaseB]
    norm_num [rise]
  have qle : a.q≤4 := by omega
  have qle' : b.q≤4 := by omega
  let A (i : ℕ) : ZMod p := (a.s+i).factorial
  let B (i : ℕ) : ZMod p := (b.s+i).factorial
  have ai : A 1≠0 := Anchor.factorial_ne_zero (by omega : a.s+1<p)
  have bj : B 3≠0 := Anchor.factorial_ne_zero (by omega : b.s+3<p)
  have eq : A 3/A 1=B 4/B 3 :=
    (Anchor.rational_criterion good qle qle' (by decide) (by decide) (by decide) (by decide) va vb).mpr rat
  have same : B 3*A 3=A 1*B 4 := by simpa only [mul_comm] using (div_eq_div_iff ai bj).mp eq
  let U := window a (B 3) 1 4 ∩ window b (A 1) 1 4
  have pair (i j : ℕ) (mi : i∈Icc 1 4) (mj : j∈Icc 1 4) (h : B 3*A i=A 1*B j) : B 3*A i∈U :=
    mem_inter.mpr ⟨mem_image.mpr ⟨i,mi,rfl⟩,mem_image.mpr ⟨j,mj,h.symm⟩⟩
  have diff : B 3*A 1≠B 3*A 3 := by
    have card := window_size good a qle (le_refl 4) va bj 1
    have exactSize : ((Icc 1 4).image (valAt a (B 3))).card=(Icc 1 4).card := by simpa [window] using card
    exact fun h => (by decide : (1:ℕ)≠3) (card_image_iff.mp exactSize (by decide) (by decide) h)
  have low : 1<U.card := one_lt_card.mpr ⟨_,pair 1 3 (by decide) (by decide) (mul_comm ..),_,
    pair 3 4 (by decide) (by decide) same,diff⟩
  have support : Shared a b := ⟨2,by decide,by rw [qa],by rw [qb];decide⟩
  have apart : a≠b ∨ B 3≠A 1 := Or.inl fun h => by have e := congrArg Anchor.q h; omega
  have upper (L : ℕ) := (mixed_intersections (L:=L) (M:=L) good qle qle' (le_refl 4) (le_refl 4)
    va vb bj apart).2.1 (Or.inl support)
  have incl (d : Anchor 1 0 p) (z : ZMod p) : window d z 1 4⊆window d z 0 4 :=
    image_subset_image (Icc_subset_Icc (by decide) le_rfl)
  have low' := low.trans_le (card_le_card (inter_subset_inter (incl a (B 3)) (incl b (A 1))))
  refine ⟨a,b,B 3,A 1,qa,qb,bj,ai,va,vb,le_antisymm (upper 1) low,?_⟩
  simpa only [window_zero] using le_antisymm (upper 0) low'

#print axioms no_hit_above_height
#print axioms sharp_two_at_good
end
end Erdos478.RisingOverlaps
