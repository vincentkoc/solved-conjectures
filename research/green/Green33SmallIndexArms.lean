import Green33CofactorArmFamily
import Green33FourArmIndex

/-! Spare directions allow every assigned label to use a progression
of index at most the fourth root, for every sufficiently large cofactor. -/
namespace Green33AllCofactorRepair
open Filter

theorem small_index_arms (J : Type*) [Fintype J] :
    ∃ K:ℕ,∀ᶠ P:ℕ+ in atTop,∃ w:J→ℕ,∃ h:ℕ,
      P.val.sqrt≤h ∧ h≤P.val.sqrt+K*(P.val.sqrt.sqrt+1) ∧
      (∀ a,Nat.gcd (w a) P.val≤P.val.sqrt.sqrt) ∧
      ∀ a b:J,a≠b→∀ x:ℤ,∃ t<h,∃ u<h,∃ e:ℤ,
        x=(w a:ℤ)*t+(w b:ℤ)*u+P.val*e := by
  classical
  obtain ⟨K,all⟩:=cofactor_arms (J × Fin 4)
  refine ⟨K,?_⟩
  filter_upwards [all] with P present
  obtain ⟨w,h,lower,upper,pair⟩:=present
  have has (a:J) : ∃ i:Fin 4,Nat.gcd (w (a,i)) P.val≤P.val.sqrt.sqrt := by
    apply four_indices P.val P.pos _ (fun _=>Nat.gcd_dvd_right ..)
    intro i j ne
    apply gcd_pair
    obtain ⟨t,_,u,_,e,eq⟩:=pair (a,i) (a,j) (fun h=>ne (congrArg Prod.snd h)) 1
    exact ⟨t,u,e,eq⟩
  choose id good using has
  refine ⟨fun a=>w (a,id a),h,lower,upper,good,?_⟩
  exact fun a b ne=>pair _ _ (fun eq=>ne (congrArg Prod.fst eq))

#print axioms small_index_arms
end Green33AllCofactorRepair
