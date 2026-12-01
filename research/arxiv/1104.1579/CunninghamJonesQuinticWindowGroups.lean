import CunninghamJonesQuinticBankFields
import CunninghamJonesQuinticWindowSquares
import CunninghamJonesQuinticBankExceptions

/-! Effective disjointness of all the shifted Jones quintic fields
in a square-root window, with at most one four-letter component. -/
namespace CunninghamChain.QuinticBanks
open Polynomial Finset Filter JonesDiscriminantRank JonesJointFields JonesFactorCounting JonesRootLifts
open scoped Classical Topology
noncomputable section

theorem window_joint_quintics {H t : ℕ} (odd : Odd t) (A : Finset ℕ)
    (inside : ∀ k∈A,k≤H) (large : 331*(H+1)^2≤t) :
    Function.Bijective (jointRestriction (rationalJones 5 t) A) ∧
      Module.finrank ℚ (∏ k∈A,rationalJones 5 t k).SplittingField=
        ∏ k∈A,(if hasRoot (t+2*k) 5 then 24 else 120) :=
  quintic_bank_criterion odd A (fun _ sub ne => window_classes odd ne (fun k hk => inside k (sub hk)) large)

def rootShifts (t : ℕ) (A : Finset ℕ) := A.filter (fun k => hasRoot (t+2*k) 5)

theorem at_most_one {H t : ℕ} (odd : Odd t) (A : Finset ℕ)
    (inside : ∀ k∈A,k≤H) (large : 331*(H+1)^2≤t) : (rootShifts t A).card≤1 := by
  have width := Nat.le_self_pow (by decide : (2:ℕ)≠0) (H+1)
  have no {a b : ℕ} (ha : a∈rootShifts t A) (hb : b∈rootShifts t A) (lt : a<b) : False := by
    obtain ⟨_,ra⟩ := mem_filter.mp ha
    obtain ⟨ib,rb⟩ := mem_filter.mp hb
    have bound := inside b ib
    have gap := parameter_separation (s:=t+2*a) (t:=t+2*b) (by omega)
      (odd.add_even (even_two.mul_right a)) (odd.add_even (even_two.mul_right b)) (by omega)
      (by decide : 0<5) ra rb
    omega
  exact card_le_one.mpr (fun a ha b hb => le_antisymm (le_of_not_gt (no hb ha)) (le_of_not_gt (no ha hb)))

theorem window_degree {H t : ℕ} (odd : Odd t) (A : Finset ℕ)
    (inside : ∀ k∈A,k≤H) (large : 331*(H+1)^2≤t) :
    Module.finrank ℚ (∏ k∈A,rationalJones 5 t k).SplittingField=
      if (rootShifts t A).Nonempty then 24*120^(A.card-1) else 120^A.card := by
  have eq := (window_joint_quintics odd A inside large).2
  rw [prod_ite (fun _ => (24:ℕ)) (fun _ => 120),prod_const,prod_const] at eq
  have card := card_filter_add_card_filter_not (s:=A) (p:=fun k => hasRoot (t+2*k) 5)
  change (rootShifts t A).card+_=A.card at card
  change _=24^(rootShifts t A).card*_ at eq
  have one := at_most_one odd A inside large
  split_ifs with h
  · have single : (rootShifts t A).card=1 := by have := card_pos.mpr h;omega
    have rest : (A.filter (fun k => ¬hasRoot (t+2*k) 5)).card=A.card-1 := by omega
    simpa only [single,rest,pow_one] using eq
  · have zero : (rootShifts t A).card=0 := by simpa only [←card_pos,Nat.not_lt,Nat.le_zero] using h
    have rest : (A.filter (fun k => ¬hasRoot (t+2*k) 5)).card=A.card := by omega
    simpa only [zero,rest,pow_zero,one_mul] using eq

def fullWindow (t : ℕ) : Prop := ∀ H,331*(H+1)^2≤t → ∀ A : Finset ℕ,(∀ k∈A,k≤H) →
    Function.Bijective (jointRestriction (rationalJones 5 t) A) ∧
      Module.finrank ℚ (∏ k∈A,rationalJones 5 t k).SplittingField=120^A.card

theorem full_of_no_near {t : ℕ} (odd : Odd t) (no : ¬nearRoot t) : fullWindow t := by
  intro H large A inside
  obtain ⟨bij,deg⟩ := window_joint_quintics odd A inside large
  refine ⟨bij,deg.trans ?_⟩
  have sq : H^2≤t := (Nat.pow_le_pow_left (by omega : H≤H+1) 2).trans (by omega)
  have len := Nat.le_sqrt'.mpr sq
  have none (k : ℕ) (hk : k∈A) : ¬hasRoot (t+2*k) 5 := fun r => no ⟨k,(inside k hk).trans len,r⟩
  calc
    _ = ∏ _k∈A,(120:ℕ) := prod_congr rfl (fun k hk => if_neg (none k hk))
    _ = _ := prod_const ..

theorem moving_exception_count (N : ℕ) :
    ((oddParameters N).filter (fun t => ¬fullWindow t)).card≤2*((3*N).sqrt+1) := by
  apply (card_le_card (t:= (oddParameters N).filter nearRoot) ?_).trans (near_count N)
  intro t ht
  obtain ⟨early,bad⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨early,by_contra fun h => bad (full_of_no_near (mem_filter.mp early).2.2 h)⟩

#print axioms window_joint_quintics
#print axioms window_degree
#print axioms moving_exception_count
end
end CunninghamChain.QuinticBanks
