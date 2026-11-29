import Erdos478FullFareyDensity

/-! # Disjoint host intervals for the complete Farey family -/
namespace Erdos478.RisingOverlaps
open Finset AnchorQuotients Real
open scoped Classical
noncomputable section

theorem floor_spacing {m q n r p h : ℕ} (qpos : 0<q) (rpos : 0<r) (lt : m*r<n*q)
    (room : (h+1)*(q*r)≤p) : m*p/q+h<n*p/r := by
  apply (Nat.le_div_iff_mul_le rpos).mpr
  apply Nat.le_of_mul_le_mul_left _ qpos
  have bound := Nat.mul_le_mul_right r (Nat.div_mul_le_self (m*p) q)
  have gap := Nat.mul_le_mul_right p (Nat.succ_le_of_lt lt)
  nlinarith only [bound,room,gap]

theorem reduced_cross {q r m n : ℕ} (qm : q.Coprime m) (rn : r.Coprime n) (qpos : 0<q)
    (eq : m*r=n*q) : q=r ∧ m=n := by
  have dq : q∣r := qm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  have dr : r∣q := rn.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm dq dr
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right qpos eq⟩

theorem disjoint_farey {p Q h : ℕ} [Fact p.Prime] (qp : Q<p) (room : Q^2*(h+1)≤p)
    {a b : Anchor 1 0 p} (ma : a∈allAnchors qp) (mb : b∈allAnchors qp) (ne : a≠b) :
    Disjoint (Icc a.s (a.s+h)) (Icc b.s (b.s+h)) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp ma
  obtain ⟨y,_,rfl⟩ := mem_image.mp mb
  obtain ⟨⟨q,m⟩,xm⟩ := x
  obtain ⟨⟨r,n⟩,ym⟩ := y
  obtain ⟨qlo,qhi,_,_,qm⟩ := farey_spec (Q:=Q) ⟨⟨q,m⟩,xm⟩
  obtain ⟨rlo,rhi,_,_,rn⟩ := farey_spec (Q:=Q) ⟨⟨r,n⟩,ym⟩
  change 2≤q at qlo
  change 2≤r at rlo
  have bound : (h+1)*(q*r)≤p := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul qhi rhi).trans_eq (pow_two Q).symm)).trans room
  apply disjoint_left.mpr
  intro i ia ib
  have A : m*p/q ≤ i ∧ i≤m*p/q+h := mem_Icc.mp ia
  have B : n*p/r ≤ i ∧ i≤n*p/r+h := mem_Icc.mp ib
  rcases lt_trichotomy (m*r) (n*q) with lt|eq|gt
  · have := floor_spacing (by omega : 0<q) (by omega : 0<r) lt bound
    omega
  · obtain ⟨qr,mn⟩ := reduced_cross qm.symm rn.symm (by omega) eq
    change q=r at qr
    change m=n at mn
    subst r;subst n
    exact ne rfl
  · rw [mul_comm q r] at bound
    have := floor_spacing (by omega : 0<r) (by omega : 0<q) gt bound
    omega

theorem full_index_card {p Q h : ℕ} [Fact p.Prime] (qp : Q<p) (room : Q^2*(h+1)≤p) :
    (indices (allAnchors qp) h).card=(∑ q∈Icc 2 Q,q.totient)*(h+1) := by
  rw [indices,card_biUnion]
  · simp [Nat.card_Icc,Nat.add_assoc,allAnchors_card]
  · intro a ha b hb ab
    exact disjoint_farey qp room ha hb ab

theorem power_separation {a b : ℝ} (hb : 0≤b) (exp : 4*a+5*b<1) {p : ℕ} (big : 4≤p) :
    (powerWindow a p)^2*(powerWindow b p+1)≤p := by
  have pos : 0<(p:ℝ) := Nat.cast_pos.mpr (by omega)
  have one : 1<(p:ℝ) := Nat.one_lt_cast.mpr (by omega)
  have fa : (powerWindow a p:ℝ)≤(p:ℝ)^a := Nat.floor_le (rpow_nonneg pos.le _)
  have fb : (powerWindow b p:ℝ)≤(p:ℝ)^b := Nat.floor_le (rpow_nonneg pos.le _)
  have hb' := Real.one_le_rpow one.le hb
  have extra : (powerWindow b p:ℝ)+1≤2*(p:ℝ)^b := by linarith
  have squares := pow_le_pow_left₀ (Nat.cast_nonneg _) fa 2
  have bound := mul_le_mul squares extra (by positivity) (by positivity)
  have root : (p:ℝ)^(2*a+b)≤sqrt p :=
    ((rpow_le_rpow_of_exponent_le one.le (by linarith : 2*a+b≤1/2)).trans_eq (sqrt_eq_rpow _).symm)
  have eq : ((p:ℝ)^a)^2*(2*(p:ℝ)^b)=2*(p:ℝ)^(2*a+b) := by
    rw [rpow_add pos,show 2*a=a*(2:ℝ) by ring,rpow_mul pos.le,rpow_two];ring
  rw [eq] at bound
  have big' : (4:ℝ)≤p := by exact_mod_cast big
  have two : (2:ℝ)≤sqrt p := (Real.le_sqrt (by norm_num) pos.le).mpr (by linarith)
  exact_mod_cast (show (powerWindow a p:ℝ)^2*((powerWindow b p:ℝ)+1)≤p by
    nlinarith only [bound,root,Real.sq_sqrt pos.le,mul_nonneg (sqrt_nonneg (p:ℝ)) (sub_nonneg.mpr two)])

#print axioms disjoint_farey
#print axioms full_index_card
#print axioms power_separation
end
end Erdos478.RisingOverlaps
