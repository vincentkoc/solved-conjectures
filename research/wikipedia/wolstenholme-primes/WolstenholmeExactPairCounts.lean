import WolstenholmeClassifiedRows
import WolstenholmeZeroProducts

/-! Exact pair counts for congruences between two entries of a row. -/
namespace WolstenholmePrime.BinomialRows
open Finset

def collisionCount (p e k : ℕ) : ℕ :=
  #{z : Fin (p^k) × Fin (p^k) | row p z.1 ≡ row p z.2 [MOD p^(e+k)]}

private def affineChange {R : Type*} [CommRing R] (v : R) (hv : 2*v=1) :
    R × R ≃ R × R where
  toFun z := (z.1-z.2,z.1+z.2+1)
  invFun z := ((z.1+z.2-1)*v,(z.2-z.1-1)*v)
  left_inv z := by
    apply Prod.ext <;> dsimp
    · linear_combination z.1*hv
    · linear_combination z.2*hv
  right_inv z := by
    apply Prod.ext <;> dsimp
    · linear_combination z.1*hv
    · linear_combination (z.2-1)*hv

private theorem finEquiv_cast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i=(i.val:ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (ZMod.natCast_zmod_val (n:=n+1) i).symm

theorem collision_count {p e : ℕ} (hp : p.Prime) (large : 7<p) (he : e≤4)
    (low : row p 1 ≡ 1 [MOD p^e]) (high : ¬row p 1 ≡ 1 [MOD p^(e+1)]) (k : ℕ) :
    collisionCount p e k=p^k+k*((p-1)*p^(k-1)) := by
  classical
  let n := p^k
  let _ : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have cp : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr
    (fun d => (not_le.mpr (show 2<p by omega)) (Nat.le_of_dvd (by decide) d))).symm
  have unit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr (cp.pow_right k)
  obtain ⟨u,hu⟩ := unit
  let v : ZMod n := ↑u⁻¹
  have hv : 2*v=1 := by rw [← hu];exact Units.mul_inv u
  let E := ((ZMod.finEquiv n).toEquiv.prodCongr (ZMod.finEquiv n).toEquiv).trans (affineChange v hv)
  have rel (z : Fin n × Fin n) :
      (row p z.1 ≡ row p z.2 [MOD p^(e+k)]) ↔ (E z).1*(E z).2=0 := by
    rw [collision_through_four hp large he low high,← ZMod.natCast_eq_natCast_iff]
    change _ ↔ (ZMod.finEquiv n z.1-ZMod.finEquiv n z.2)*
      (ZMod.finEquiv n z.1+ZMod.finEquiv n z.2+1)=0
    simp only [finEquiv_cast,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    constructor <;> intro eq <;> linear_combination eq
  rw [← zero_product_count hp k]
  unfold collisionCount
  apply card_bij (fun z _ => E z)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(rel z).mp (mem_filter.mp hz).2⟩
  · intro z _ w _ eq
    exact E.injective eq
  · intro w hw
    refine ⟨E.symm w,mem_filter.mpr ⟨mem_univ _,(rel _).mpr ?_⟩,E.apply_symm_apply _⟩
    simpa only [E.apply_symm_apply] using (mem_filter.mp hw).2

theorem third_order_pair_count {p : ℕ} (hp : p.Prime) (large : 7<p)
    (non : ¬ WolstenholmePrime.IsWolstenholmePrime p) (k : ℕ) :
    collisionCount p 3 k=p^k+k*((p-1)*p^(k-1)) := by
  exact collision_count hp large (by decide) (row_cube hp large 1)
    (fun h => non ((original_test p).mpr ⟨large,hp,h⟩)) k

theorem fourth_order_pair_count {p : ℕ} (wp : WolstenholmePrime.IsWolstenholmePrime p)
    (high : ¬row p 1 ≡ 1 [MOD p^5]) (k : ℕ) :
    collisionCount p 4 k=p^k+k*((p-1)*p^(k-1)) := by
  obtain ⟨large,hp,low⟩ := (original_test _).mp wp
  exact collision_count hp large (by decide) low high k

#print axioms WolstenholmePrime.BinomialRows.collision_count
#print axioms WolstenholmePrime.BinomialRows.third_order_pair_count
#print axioms WolstenholmePrime.BinomialRows.fourth_order_pair_count

end WolstenholmePrime.BinomialRows
