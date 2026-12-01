import Green75RichCarrierIncidences
import Green75AlgebraicLineCarriers

/-! A line of imbalance at most d-1+E for points on a degree-d curve with E exceptions. -/
noncomputable section
namespace Green75LowDegreeBalancedLine
open Finset MvPolynomial Green75AffineSlopeCoordinates Green75LocalRayImbalance
open Green75RichCarrierIncidences Green75AlgebraicLineCarriers

theorem cross_on_line {a : ℝ} {L p q x : Point} (pL : lies a L p) (qL : lies a L q)
    (xL : lies a L x) : Green75.cross p q x=0 := by
  unfold lies at *
  have hq : q.2-p.2=L.1*(abscissa a q-abscissa a p) := by linarith
  have hx : x.2-p.2=L.1*(abscissa a x-abscissa a p) := by linarith
  have det : Green75.cross p q x = (abscissa a q-abscissa a p)*(x.2-p.2)-
      (q.2-p.2)*(abscissa a x-abscissa a p) := by unfold Green75.cross abscissa;ring
  rw [det,hx,hq]
  ring

theorem curve_bound (X : Finset Point) {F : Plane} (nz : F≠0) {d : ℕ} (hd : F.totalDegree ≤ d)
    (onF : ∀ p∈X, eval ![p.1,p.2] F=0) (hn : 2 ≤ X.card) :
    ∃ p∈X, ∃ q∈X, p≠q ∧ Green75.imbalance X p q ≤ (d-1:ℕ) := by
  classical
  by_contra! bad
  let D := d-1
  obtain ⟨a,inj⟩ := generic X
  let H := rich X a D
  have small : H.card ≤ F.totalDegree := by
    apply degree_cost a H F nz
    intro L hL
    apply rich_vanishing a X inj onF L
    have size : D+2 ≤ (linePoints X a L).card := (mem_filter.mp hL).2
    dsimp [D] at size
    omega
  have many : 2*D+1 ≤ H.card := many_lines X a inj bad hn
  by_cases h : 2≤d
  · dsimp [D] at many
    omega
  · have one : H.card=1 := by omega
    obtain ⟨L,hL⟩ := card_eq_one.mp one
    have allp (p : Point) (hp : p∈X) : lies a L p := by
      obtain ⟨M,hM,hm,_⟩ := covers X a inj (D := D) bad hn hp
      change M∈H at hM
      rw [hL,mem_singleton] at hM
      subst M
      exact (mem_filter.mp hm).2
    obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (by omega : 1<X.card)
    have zero : Green75.imbalance X p q=0 := by
      rw [imbalance_sum]
      have zeros (x : Point) (hx : x∈X) : sgn (Green75.cross p q x)=0 := by
        simp [cross_on_line (allp p hp) (allp q hq) (allp x hx),sgn]
      rw [sum_eq_zero zeros,abs_zero]
    have := bad p hp q hq pq
    omega

theorem uniform_sign_bound (A : Finset Point) (p q : Point) :
    |∑ x ∈ A, sgn (Green75.cross p q x)| ≤ (A.card:ℤ) := by
  calc
    _ ≤ ∑ x ∈ A, |sgn (Green75.cross p q x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ A, (1:ℤ) := by
      apply sum_le_sum
      intro x _
      by_cases h : Green75.cross p q x=0
      · simp [h,sgn]
      · exact (abs_sgn h).le
    _ = _ := by simp

theorem extension_cost {X A : Finset Point} (sub : A⊆X) (p q : Point) :
    Green75.imbalance X p q ≤ Green75.imbalance A p q+((X\A).card:ℤ) := by
  classical
  rw [imbalance_sum,imbalance_sum]
  conv_lhs => rw [← sdiff_union_of_subset sub,sum_union sdiff_disjoint]
  rw [add_comm (∑ x ∈ X\A, _)]
  exact (abs_add_le ..).trans (add_le_add (le_refl _) (uniform_sign_bound _ _ _))

theorem with_exceptions (X : Finset Point) {F : Plane} (nz : F≠0) {d : ℕ} (hd : F.totalDegree ≤ d)
    (hn : 2 ≤ X.card) :
    ∃ p∈X, ∃ q∈X, p≠q ∧ Green75.imbalance X p q ≤
      ((d-1:ℕ):ℤ)+((X.filter fun x => eval ![x.1,x.2] F≠0).card:ℤ) := by
  classical
  let A := X.filter fun x => eval ![x.1,x.2] F=0
  have sub : A⊆X := filter_subset _ _
  have diff : X\A = X.filter fun x => eval ![x.1,x.2] F≠0 := by ext p;by_cases h : p∈X <;> simp [A,h]
  by_cases ha : 2≤A.card
  · obtain ⟨p,hp,q,hq,pq,b⟩ := curve_bound A nz hd (fun _ h => (mem_filter.mp h).2) ha
    refine ⟨p,sub hp,q,sub hq,pq,?_⟩
    have e := extension_cost sub p q
    rw [diff] at e
    omega
  · obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (by omega : 1<X.card)
    refine ⟨p,hp,q,hq,pq,?_⟩
    have h : Green75.imbalance X p q ≤ ((X.erase p).card:ℤ) := by
      rw [imbalance_sum,← sum_erase_add X _ hp]
      simpa only [Green75.cross_self_left,show sgn 0=0 by simp [sgn],add_zero] using
        (uniform_sign_bound (X.erase p) p q)
    have size := card_sdiff_add_card_eq_card sub
    rw [diff] at size
    rw [card_erase_of_mem hp] at h
    omega

theorem cubic_with_exceptions (X : Finset Point) {F : Plane} (nz : F≠0) (deg : F.totalDegree ≤ 3)
    (hn : 2 ≤ X.card) :
    ∃ p∈X, ∃ q∈X, p≠q ∧ Green75.imbalance X p q ≤
      2+((X.filter fun x => eval ![x.1,x.2] F≠0).card:ℤ) := with_exceptions X nz deg hn

#print axioms Green75LowDegreeBalancedLine.cross_on_line
#print axioms Green75LowDegreeBalancedLine.curve_bound
#print axioms Green75LowDegreeBalancedLine.uniform_sign_bound
#print axioms Green75LowDegreeBalancedLine.extension_cost
#print axioms Green75LowDegreeBalancedLine.with_exceptions
#print axioms Green75LowDegreeBalancedLine.cubic_with_exceptions
end Green75LowDegreeBalancedLine
