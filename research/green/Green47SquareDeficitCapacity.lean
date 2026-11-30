import Green47ProgressionDeficits
import Green47BinaryAnticodeLength

/-! Each reduced class gives one binary sign vector of the exceptional labels.
Its maximum weight controls the number of labels by the anticode bound. -/

namespace Green47SquareDeficitCapacity

open Finset Filter Arxiv.«2211.10788».PrimeObstruction Green47LocalSquareDeficit
  Green47ProgressionDeficits Green47NonsquareProgressions Green47FiniteOutlierCertificates
  Green47BinaryAnticodeLength

theorem weight_bound (S : Set ℤ) (cap : capped S) {h : ℕ} (dense : meets S h)
    (D : Finset ℤ) (sub : (D:Set ℤ) ⊆ S) {M : ℕ} [NeZero M]
    (period : ∀ a∈D, 4*a.natAbs ∣ M) (u : (ZMod M)ˣ) :
    weight D (fun a => unitSymbol a) u ≤ h+1 := by
  classical
  let B := D.filter (fun a => unitSymbol a u= -1)
  have all := (cap.and (injective_eventually B)).and (eventually_gt_atTop 2)
  obtain ⟨N,later⟩ := eventually_atTop.mp all
  obtain ⟨p,hp,pp,cls,small⟩ := dense M (u:ZMod M).val (NeZero.pos M)
    (ZMod.val_coe_unit_coprime u) N
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨⟨maximal,inj⟩,odd⟩ := later p hp.le
  have localBudget := charge (by omega : p≠2) S B (fun _ ha => sub (mem_filter.mp ha).1) inj
    (fun a ha => ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp
      ((on_class (period a (mem_filter.mp ha).1) u cls).trans (mem_filter.mp ha).2))
    (maximal pp)
  have size : weight D (fun a => unitSymbol a) u=B.card := by simp [weight,B,sum_boole]
  omega

theorem bound (S : Set ℤ) (h : ℕ) (cap : capped S) (dense : meets S h) :
    {a∈S | ¬IsSquare a}.Finite ∧ {a∈S | ¬IsSquare a}.ncard ≤ capacity (h+1) := by
  apply finite_bound
  intro D sub
  have ns (a : ℤ) (ha : a∈D) : ¬IsSquare a := (sub ha).2
  let M := modulus D
  let : NeZero M := ⟨(modulus_pos ns).ne'⟩
  apply length (U := (ZMod M)ˣ) (fun a => unitSymbol a)
  · exact fun a ha u => symbol_sign (divides ha) u
  · exact fun a ha u v => symbol_mul (divides ha) u v
  · intro a ha
    obtain ⟨p,hp,pp,negative⟩ := large_negative_symbol (ns a ha) M
    have co := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos M) hp)
    exact ⟨ZMod.unitOfCoprime p co,(symbol_at_unit (divides ha) co).trans negative⟩
  · exact weight_bound S cap dense D (fun _ ha => (sub ha).1) (fun _ ha => divides ha)

end Green47SquareDeficitCapacity

#print axioms Green47SquareDeficitCapacity.weight_bound
#print axioms Green47SquareDeficitCapacity.bound
