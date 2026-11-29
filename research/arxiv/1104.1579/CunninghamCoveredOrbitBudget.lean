import CunninghamCoveredOrbitForms

/-! An explicit fraction of the available presieve primes masks the unselected
positions in a growing interval along the surviving orbit. -/
namespace CunninghamChain.PrimeReturns.ConjugateCover
open Finset

def extra (k z : ℕ) : ℕ := z/(2*(k+2))
def reserve (k D : ℕ) : ℕ := 2*(D+1+(k+1)*(2*D+56))

theorem growing_residue (first : Bool) (W : ℕ) (wp : 0<W)
    (J : Finset ℕ) (D k : ℕ) (num : J.card=k)
    (ok : ∀ j∈J, (0<j ∧ j%36∈freeSites) ∧ j≤D)
    (room : reserve k D≤W.primeFactors.card) :
    let e := J.orderEmbOfFin num
    ∃ v : ℕ, (∀ i, (slope (e i)*v+intercept first (e i)).Coprime W) ∧
      ∀ n : ℕ, W<n → n ≡ v [MOD W] → ∀ j≤D+extra k W.primeFactors.card,
        j∉J → ¬(orbitValue first (center first n) j).Prime := by
  classical
  let e := J.orderEmbOfFin num
  let H := extra k W.primeFactors.card
  let F := range (D+H+1) \ J
  let L := 2*D+H+56
  have inside (i : Fin k) : e i∈J := J.orderEmbOfFin_mem num i
  have budget : F.card+(k+1)*L≤W.primeFactors.card := by
    have fc : F.card≤D+H+1 := (card_le_card sdiff_subset).trans_eq (card_range _)
    have cost : (2*(k+2))*H≤W.primeFactors.card := Nat.mul_div_le _ _
    dsimp [reserve] at room
    apply (Nat.add_le_add_right fc _).trans
    dsimp [L]
    nlinarith only [room,cost]
  have valid (j : ℕ) (hj : j∈F) : 0<slope j ∧ slope j≤2^L ∧
      ∀ i : Fin k, slope j*intercept first (e i)≤2^L ∧ slope (e i)*intercept first j≤2^L ∧
        slope j*intercept first (e i)≠slope (e i)*intercept first j := by
    obtain ⟨range,miss⟩ := mem_sdiff.mp hj
    have lim := mem_range.mp range
    obtain ⟨sp,sl,cl⟩ := form_bounds first j
    refine ⟨sp,sl.trans (Nat.pow_le_pow_right (by decide) (by dsimp [L];omega)),?_⟩
    intro i
    have ib := (ok (e i) (inside i)).2
    obtain ⟨_,il,vl⟩ := form_bounds first (e i)
    have mul₁ := Nat.mul_le_mul sl vl
    have mul₂ := Nat.mul_le_mul il cl
    rw [←pow_add] at mul₁ mul₂
    refine ⟨mul₁.trans (Nat.pow_le_pow_right (by decide) (by dsimp [L];omega)),
      mul₂.trans (Nat.pow_le_pow_right (by decide) (by dsimp [L];omega)),?_⟩
    exact affine_nondegenerate first (by cases first <;> decide) (by decide : 0<step)
      (fun eq => miss (eq ▸ inside i))
  obtain ⟨v,cop,mask⟩ := AffineMask.affine_supported_mask W wp (fun i => slope (e i))
    (fun i => intercept first (e i)) F slope (intercept first) L budget
    (fun p pp => by
      obtain ⟨n,avoid⟩ := selected_admissible first J (fun j hj => (ok j hj).1) p pp
      exact ⟨n,fun i => avoid (e i) (inside i)⟩) valid
  refine ⟨v,cop,?_⟩
  intro n large same j lim miss
  rw [←affine_value]
  exact mask n large same j (mem_sdiff.mpr ⟨mem_range.mpr (by omega),miss⟩)

#print axioms growing_residue
end CunninghamChain.PrimeReturns.ConjugateCover
