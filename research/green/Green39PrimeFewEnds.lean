import Green39PrimeTestBlockCover
import Green39ErodedIntervalGrowth

/-! # Prime translate covers with few ends in one cyclic direction -/

open Finset Real Green39ProgressionErosion Green39WeightedSubsetAverage Green39IndependentHitting
open scoped Classical Pointwise

namespace Green39PrimeFewEnds

theorem interval_card {p : ℕ} [Fact p.Prime] {d : ZMod p} (nz : d≠0)
    {m : ℕ} (fit : m ≤ p) : (interval d m).card=m := by
  unfold interval
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  change i • d=j • d at eq
  simp only [nsmul_eq_mul] at eq
  have cast : (i : ZMod p)=(j : ZMod p) := mul_right_cancel₀ nz eq
  have v := congrArg ZMod.val cast
  change (i : ZMod p).val=(j : ZMod p).val at v
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le fit),ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le fit)] at v

private theorem reflected {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) (d : G) (t : ℕ) :
    T-interval (-d) t=T+interval d t := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_add.mpr ⟨x,hx,i • d,mem_image.mpr ⟨i,hi,rfl⟩,by simp⟩
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_sub.mpr ⟨x,hx,i • (-d),mem_image.mpr ⟨i,hi,rfl⟩,by simp⟩

theorem bound {p : ℕ} [Fact p.Prime] (T : Finset (ZMod p)) (nonempty : T.Nonempty) (fit : 2*T.card ≤ p)
    {d : ZMod p} (nz : d≠0) {s q : ℝ} (sp : 0 < s) (qp : 0 < q) (sq : s+q=1) :
    avg s q univ (fun A : Finset (ZMod p) => mark (A+T=univ)) ≤
      exp (-(p:ℝ)*s*q^T.card/(3*((ends T d).card+1))) := by
  let B := interval (-d) T.card
  have dim : B.card=T.card := interval_card (neg_ne_zero.mpr nz) (by omega)
  have bn : B.Nonempty := card_pos.mp (dim.symm ▸ card_pos.mpr nonempty)
  have dp := card_pos.mpr (nonempty.sub bn)
  have denpos : (0:ℝ) < (T-B).card := by exact_mod_cast dp
  have tn : 0 < T.card := card_pos.mpr nonempty
  have large := expansion T d (T.card-1)
  rw [Nat.sub_add_cancel tn] at large
  have size : (T-B).card ≤ T.card*((ends T d).card+1) := by
    change (T-interval (-d) T.card).card≤_
    rw [reflected]
    calc
      _ ≤ _ := large
      _ ≤ _ := by
        have h := Nat.mul_le_mul_right ((ends T d).card) (Nat.sub_le T.card 1)
        rw [Nat.mul_add,Nat.mul_one]
        omega
  have a := Green39PrimeTestBlockCover.bound (Fact.out : p.Prime) T B bn dim.le fit sp qp sq
  rw [dim] at a
  apply a.trans (exp_le_exp.mpr ?_)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have realSize : ((T-B).card:ℝ) ≤ (T.card:ℝ)*((ends T d).card+1) := by exact_mod_cast size
  have mult := mul_le_mul_of_nonneg_left realSize (show 0 ≤ (p:ℝ)*s*q^T.card*3 by positivity)
  nlinarith only [mult]

#print axioms interval_card
#print axioms bound

end Green39PrimeFewEnds
