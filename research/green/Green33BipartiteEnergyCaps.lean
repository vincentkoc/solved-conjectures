import Green33BipartiteMixedEnergy

/-! Pointwise energy accounting for two pieces with bounded internal sums. -/
namespace Green33BipartiteEnergy
open Finset Green33Multiplicity
open scoped Pointwise

private theorem bounded_point {x k M : ℕ} (cap : x≤M) (le : x≤k) :
    x^2≤2*x+M*(k-2) := by
  by_cases low : x≤2
  · have := Nat.mul_le_mul_right x low
    nlinarith
  · have d : x-2+2=x := by omega
    have b := Nat.mul_le_mul cap (Nat.sub_le_sub_right le 2)
    nlinarith only [b,congrArg (x*·) d]

private theorem ordered_point (a d z M : ℕ) (cap : a+d≤M) :
    (a+(a+d)+2*z)^2+2*(a^2+(a+d)^2) ≤
      6*(a+(a+d))+4*z^2+4*M*(a+(a+d)+2*z-2) := by
  let P := a+(a+d)
  let T := P+2*z-2
  by_cases low : P+2*z≤1
  · have ha : a=0 := by dsimp [P] at low;omega
    have hz : z=0 := by omega
    have hd : d≤1 := by dsimp [P] at low;omega
    subst a;subst z;interval_cases d <;> simp
  · have e : T+2=P+2*z := by dsimp [T];omega
    have dfit : d≤T+2 := by dsimp [P] at e;omega
    have slope : 2*P+d≤4*M := by dsimp [P];omega
    have lin := Nat.mul_le_mul_right d dfit
    have m := Nat.mul_le_mul_right T slope
    have scale := congrArg (2*P*·) e
    change (P+2*z)^2+2*(a^2+(a+d)^2)≤6*P+4*z^2+4*M*T
    dsimp only [P] at lin m scale ⊢
    nlinarith only [lin,m,scale,Nat.zero_le a]

private theorem mixed_point {x y z M : ℕ} (cx : x≤M) (cy : y≤M) :
    (x+y+2*z)^2+2*(x^2+y^2)≤6*(x+y)+4*z^2+4*M*(x+y+2*z-2) := by
  rcases le_total x y with le|le
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    exact ordered_point x d z M cy
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    simpa only [add_comm y (y+d),add_comm (y^2) ((y+d)^2)] using ordered_point y d z M cx

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def tail (A : Finset G) := ∑ t, (reps A t-2)

/-- Internal representations at each sum weight the excess ordered pairs at that sum. -/
def charge (I J : Finset G) := ∑ t,max (reps I t) (reps J t)*(reps (I∪J) t-2)

theorem charge_le (I J : Finset G) (M : ℕ) (ci : ∀ t,reps I t≤M) (cj : ∀ t,reps J t≤M) :
    charge I J≤M*tail (I∪J) := by
  unfold charge tail
  rw [mul_sum]
  exact sum_le_sum fun t _ => Nat.mul_le_mul_right _ (max_le (ci t) (cj t))

theorem energy_upper (I J : Finset G) (ds : Disjoint I J) :
    (∑ t,(reps (I∪J) t)^2)+2*((∑ t,(reps I t)^2)+(∑ t,(reps J t)^2)) ≤
      6*(I.card^2+J.card^2)+4*(∑ t,(mixed I J t)^2)+4*charge I J := by
  have pt (t : G) := mixed_point (z:=mixed I J t) (le_max_left (reps I t) (reps J t))
    (le_max_right (reps I t) (reps J t))
  simp_rw [←split I J ds] at pt
  have bound := sum_le_sum (s:=univ) (fun t _ => pt t)
  have si : (∑ t,reps I t)=I.card^2 := by simpa only [pow_two,mixed,reps] using mixed_mass I I
  have sj : (∑ t,reps J t)=J.card^2 := by simpa only [pow_two,mixed,reps] using mixed_mass J J
  simpa only [mul_assoc,sum_add_distrib,←mul_sum,si,sj,charge] using bound

theorem piece_upper (I A : Finset G) (sub : I⊆A) (M : ℕ) (cap : ∀ t,reps I t≤M) :
    (∑ t,(reps I t)^2)≤2*I.card^2+M*tail A := by
  have le (t : G) : reps I t≤reps A t := by
    apply card_le_card
    intro p hp
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sub (mem_product.mp hp).1,sub (mem_product.mp hp).2⟩,eq⟩
  have bound := sum_le_sum (s:=univ) (fun t _ => bounded_point (cap t) (le t))
  have si : (∑ t,reps I t)=I.card^2 := by simpa only [pow_two,mixed,reps] using mixed_mass I I
  simpa only [sum_add_distrib,←mul_sum,si,tail] using bound

#print axioms charge_le
#print axioms energy_upper
#print axioms piece_upper
end Green33BipartiteEnergy
