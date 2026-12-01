import Green69GridAffineCapacity

/-! A collinear subset of three parallel lattice layers, each on a sphere, has at most three points. -/
namespace Green69LayerSphereLines
open Finset Green69GridAffineCapacity

def height {m r : ℕ} (x : Grid m (r+1)) : ℕ := (x 0).val
def energy {m r : ℕ} (x : Grid m (r+1)) : ℕ := ∑ i : Fin r, (x i.succ).val^2
noncomputable def square {r : ℕ} (u : Space r) : ℝ := ∑ i, u i^2

theorem lift_square {m r : ℕ} (x : Grid m (r+1)) :
    square (lift x)=1+(height x:ℝ)^2+(energy x:ℝ) := by
  simp [square,Fintype.sum_option,Fin.sum_univ_succ,height,energy,lift,add_assoc]

theorem expansion {r : ℕ} (o v : Space r) (a : ℝ) :
    square (a • v+o)=square o + 2*(∑ i, v i*o i)*a+square v*a^2 := by
  simp only [square,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem sphere_cap {m r : ℕ} (S : Finset (Grid m r)) (o v : Space r)
    (param : ∀ x∈S, ∃ a : ℝ, lift x=a • v+o)
    (B : ℝ) (level : ∀ x∈S, square (lift x)=B) : S.card ≤ 2 := by
  by_contra! too
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp too
  obtain ⟨a,ha⟩ := param x hx
  obtain ⟨b,hb⟩ := param y hy
  obtain ⟨c,hc⟩ := param z hz
  have ab : a ≠ b := fun h => xy (lift_injective (ha.trans (h ▸ hb.symm)))
  have ac : a ≠ c := fun h => xz (lift_injective (ha.trans (h ▸ hc.symm)))
  have bc : b ≠ c := fun h => yz (lift_injective (hb.trans (h ▸ hc.symm)))
  have vn : v≠0 := by
    intro zero
    exact xy (lift_injective (by simpa [zero] using ha.trans (by simpa [zero] using hb.symm)))
  have pos : 0 < square v := by
    obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by simpa [funext_iff] using vn
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  let D := 2*∑ i, v i*o i
  have hpoly (u : ℝ) {w : Grid m r} (hw : w∈S) (h : lift w=u • v+o) :
      square o+D*u+square v*u^2=B := by
    have eqn := level w hw
    rw [h,expansion] at eqn
    exact eqn
  have rootA := hpoly a hx ha
  have rootB := hpoly b hy hb
  have rootC := hpoly c hz hc
  have chord (u w : ℝ) (ne : u ≠ w) (h₁ : square o+D*u+square v*u^2=B)
      (h₂ : square o+D*w+square v*w^2=B) : D+square v*(u+w)=0 := by
    apply (mul_eq_zero.mp (show (u-w)*(D+square v*(u+w))=0 by linear_combination h₁-h₂)).resolve_left (sub_ne_zero.mpr ne)
  have one := chord a b ab rootA rootB
  have two := chord a c ac rootA rootC
  exact bc (by apply (mul_right_inj' pos.ne').mp;linear_combination one-two)

theorem three_layers {m r : ℕ} (S : Finset (Grid m (r+1))) (B : ℕ → ℕ)
    (levels : ∀ x∈S, height x < 3 ∧ energy x=B (height x))
    (col : Collinear ℝ (lift '' (S : Set (Grid m (r+1))))) : S.card ≤ 3 := by
  obtain ⟨o,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k:=ℝ) _).mp col
  have param (x : Grid m (r+1)) (hx : x∈S) : ∃ a : ℝ, lift x=a • v+o :=
    h _ ⟨x,hx,rfl⟩
  by_cases flat : v (some 0)=0
  · rcases S.eq_empty_or_nonempty with empty|⟨x,hx⟩
    · simp [empty]
    have common (y : Grid m (r+1)) (hy : y∈S) : height y=height x := by
      obtain ⟨a,ha⟩ := param x hx
      obtain ⟨b,hb⟩ := param y hy
      have xa := congrFun ha (some 0)
      have yb := congrFun hb (some 0)
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,flat,mul_zero,zero_add] at xa yb
      exact_mod_cast (show (height y:ℝ)=(height x:ℝ) from yb.trans xa.symm)
    apply (sphere_cap S o v param (1+(height x:ℝ)^2+(B (height x):ℝ)) ?_).trans (by decide)
    intro y hy
    rw [lift_square,(levels y hy).2,common y hy]
  · apply (card_le_card_of_injOn height (fun x hx => mem_range.mpr (levels x hx).1) ?_).trans_eq (card_range _)
    intro x hx y hy same
    obtain ⟨a,ha⟩ := param x hx
    obtain ⟨b,hb⟩ := param y hy
    have xa := congrFun ha (some 0)
    have yb := congrFun hb (some 0)
    change (height x:ℝ)=a*v (some 0)+o (some 0) at xa
    change (height y:ℝ)=b*v (some 0)+o (some 0) at yb
    rw [same] at xa
    have ab := mul_right_cancel₀ flat (add_right_cancel (xa.symm.trans yb))
    exact lift_injective (ha.trans (ab ▸ hb.symm))

#print axioms Green69LayerSphereLines.height
#print axioms Green69LayerSphereLines.energy
#print axioms Green69LayerSphereLines.square
#print axioms Green69LayerSphereLines.lift_square
#print axioms Green69LayerSphereLines.expansion
#print axioms Green69LayerSphereLines.sphere_cap
#print axioms Green69LayerSphereLines.three_layers
end Green69LayerSphereLines
