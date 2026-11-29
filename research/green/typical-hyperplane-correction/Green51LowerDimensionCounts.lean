import Green51CeilingAddressWitnesses

/-! # A matching family of distinct dimensions in a dyadic window -/

open scoped Pointwise

open Finset Green51UnevenAddresses
namespace Green51CorrectionDistribution

theorem address_range {X P b s : ℕ} (hp : 0< P) (width : 4*P≤ X)
    (scale : 4*s≤ X) (q : 2^s=4*P*X) (hb : b∈Ico (3*P) (4*P)) :
    X≤ slots (2^s) b ∧ slots (2^s) b+s< 2*X := by
  obtain ⟨bl,bu⟩ := mem_Ico.mp hb
  let m := slots (2^s) b
  have bpos : 0< b := by omega
  obtain ⟨low,high⟩ := slots_bracket (show 0< 2^s by positivity) bpos
  change (m-1)*b< 2^s at low
  change 2^s≤ m*b at high
  have xlow : X≤ m := by
    by_contra! less
    have v := Nat.mul_lt_mul_of_pos_right less bpos
    have k := Nat.mul_le_mul_left X bu.le
    nlinarith only [v,k,high,q]
  have mul := Nat.mul_le_mul_left (m-1) bl
  have small : (3*(m-1))*P< (4*X)*P := by nlinarith only [mul,low,q]
  have bound : 3*(m-1)< 4*X := lt_of_mul_lt_mul_right' small
  exact ⟨xlow,by change m+s< 2*X;omega⟩

theorem distinct_addresses {Q b c : ℕ} (hq : 0< Q) (hb : 0< b) (bc : b< c)
    (room : c≤ slots Q b) : slots Q b≠slots Q c := by
  intro eq
  let m := slots Q b
  have mpos : 0< m := Nat.succ_pos _
  have high : Q≤ m*b := (slots_bracket hq hb).2
  have low : (m-1)*c< Q := by change (slots Q b-1)*c< Q;rw [eq];exact (slots_bracket hq (by omega)).1
  change c≤ m at room
  have step := Nat.mul_le_mul_left m (show b+1≤ c by omega)
  have prod : (m-1)*c+c=m*c := by rw [←Nat.succ_mul,show (m-1).succ=m by omega]
  nlinarith only [step,prod,low,high,room]

theorem lower_count {X P s : ℕ} (hp : 0< P) (width : 4*P≤ X)
    (scale : 4*s≤ X) (q : 2^s=4*P*X) : P≤ (rare X (s+2)).card := by
  let f (b : ℕ) := slots (2^s) b+s
  let J := Ico (3*P) (4*P)
  have range (b : ℕ) (hb : b∈J) : X≤ slots (2^s) b ∧ slots (2^s) b+s< 2*X := address_range hp width scale q hb
  have lands : Set.MapsTo f (J : Set ℕ) (rare X (s+2) : Set ℕ) := by
    intro b hb
    have h := range b hb
    have bb := (mem_Ico.mp hb).1
    have bound := address_value s (b:=b) (by omega)
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by dsimp [f];omega,h.2⟩,?_⟩
    change 2*(slots (2^s) b+s+1-(s+2))*value (slots (2^s) b+s) 1≤ 2^(slots (2^s) b+s)
    rw [show slots (2^s) b+s+1-(s+2)=slots (2^s) b-1 by omega]
    exact bound
  have inj : (J : Set ℕ).InjOn f := by
    intro b hb c hc eq
    have be := mem_Ico.mp hb
    have ce := mem_Ico.mp hc
    have sub : slots (2^s) b=slots (2^s) c := Nat.add_right_cancel eq
    rcases lt_trichotomy b c with a|a|a
    · exact (distinct_addresses (by positivity) (by omega) a (by have h := (range b hb).1;omega) sub).elim
    · exact a
    · exact (distinct_addresses (by positivity) (by omega) a (by have h := (range c hc).1;omega) sub.symm).elim
  have cnt := card_le_card_of_injOn f lands inj
  have card : J.card=P := by simp [J];omega
  simpa only [card] using cnt

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.address_range
#print axioms Green51CorrectionDistribution.distinct_addresses
#print axioms Green51CorrectionDistribution.lower_count
