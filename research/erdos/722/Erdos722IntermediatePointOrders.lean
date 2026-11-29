import Erdos722FiniteFlagPath

/-! # Every intermediate binary group order occurs at bounded edit distance -/
namespace Erdos722.EditSpectrum
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem motion_order_power (hd : 3≤d) (a : AllFillings d) :
    ∃ j≤2*(d+1),Nat.card (motionGroup hd a)=2^j := by
  apply (Nat.dvd_prime_pow Nat.prime_two).mp
  have h := AddSubgroup.card_dvd_of_injective (restrict hd a) (restrict_injective hd a)
  have card : Nat.card (Option (Fin d) → Fibre)=4^(d+1) := by
    simp [Nat.card_eq_fintype_card,Fibre]
  rwa [card,show 4=2^2 by decide,←pow_mul] at h

private theorem hit_power (f : ℕ → ℕ) (j : ℕ) (first : f 0≤2^j)
    (binary : ∀ n,∃ s : ℕ,f n=2^s) (N : ℕ)
    (step : ∀ n<N,f (n+1)≤2*f n) (last : 2^j≤f N) :
    ∃ n≤N,f n=2^j := by
  induction N with
  | zero => exact ⟨0,le_rfl,le_antisymm first last⟩
  | succ N ih =>
    by_cases le : 2^j≤f N
    · obtain ⟨n,hn,h⟩ := ih (fun i hi => step i (by omega)) le
      exact ⟨n,by omega,h⟩
    · obtain ⟨s,hs⟩ := binary N
      have lt : (2:ℕ)^s<2^j := by omega
      have ex := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
      have cap := Nat.pow_le_pow_right (by decide : 0<2) (show s+1≤j by omega)
      rw [pow_succ] at cap
      have h := step N (by omega)
      exact ⟨N+1,le_rfl,le_antisymm (by omega) last⟩

theorem attain_in_ball (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) (k j : ℕ)
    (lo : 2*(d+1-3*k)≤j) (hi : j≤2*(d+1)) :
    ∃ b : AllFillings d,(changed a b).card≤k ∧ Nat.card (automorphisms (design d hd b))=2^j := by
  obtain ⟨g,_,law⟩ := maximal_group_gauge hd a maximal
  obtain ⟨u,rfl⟩ := filling_from_gauge (pathArray d hd) a g fun t => (law t).mpr
  let S := front hd k
  obtain ⟨o,h⟩ := clear_point hd
  have clear (B) (mem : B∈S) := h B (front_subset hd k mem)
  let f (n : ℕ) := Nat.card (motionGroup hd (flagged g u S (profile S n)))
  have first : f 0≤2^j := by
    dsimp only [f]
    rw [first_profile,empty_flag,motion_group_order]
    apply (front_upper hd k g u).trans
    rwa [show 4=2^2 by decide,←pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2)]
  have last : 2^j≤f (6*S.card) := by
    dsimp only [f]
    rw [flagged_congr_on g u S _ (fun _ => 6) (last_profile S),full_flag hd g u S o clear,
      motion_group_order,maximal,show 4=2^2 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) hi
  have step (n) (hn : n<6*S.card) : f (n+1)≤2*f n := by
    obtain ⟨m,_,hm,eq⟩ := profile_step (hd:=hd) g u S o clear hn
    exact eq.le.trans (Nat.mul_le_mul_right _ hm)
  obtain ⟨n,_,eq⟩ := hit_power f j first (fun n => by
    obtain ⟨s,_,hs⟩ := motion_order_power hd (flagged g u S (profile S n))
    exact ⟨s,hs⟩) _ step last
  exact ⟨flagged g u S (profile S n),
    (card_le_card (changed_interpolate g u S _)).trans (front_card hd k),(motion_group_order ..).symm.trans eq⟩

#print axioms motion_order_power
#print axioms attain_in_ball
end
end Erdos722.EditSpectrum
