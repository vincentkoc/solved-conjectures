import Erdos478PrimeCriticalNorm
import Erdos478PrimeCharacteristicBlocks
import Erdos478GapNonsquareFrobenius
import Erdos478SplitSlopeBaseChange
import Erdos478TranslatedGapPolynomials

/-! A non-square test on the second base-prime digit of a prime gap
forces an odd-period obstruction in every splitting field. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial LocalSpacing
noncomputable section

def signedDigit (q k : ℕ) (a : ZMod q) : ZMod q :=
  (-1)^(k/2)*(1-(1+a)^k)

theorem descend_characteristic_norm {K : Type*} [Field K] {q m : ℕ}
    [Fact q.Prime] [CharP K q] {f : K[X]} (sf : f.Splits) (mf : f.Monic)
    (odd : Odd f.natDegree) (form : f=X*(auxiliaryCore K q)^(m+1)-1)
    (even : Even (q-1)) (cop : (q-1).Coprime (m+2))
    (hn : (m:K)+1≠0) (hb : (m:K)+2≠0) :
    (f.roots.map f.derivative.eval).prod=1-((m:K)+2)^(m+2) := by
  let φ := algebraMap K (AlgebraicClosure K)
  have mapped : f.map φ=X*(auxiliaryCore (AlgebraicClosure K) q)^(m+1)-1 := by
    simp [form,auxiliaryCore]
  have h := first_characteristic_norm (sf.map φ) (mf.map φ) (by simpa using odd)
    (IsAlgClosed.splits _) (IsAlgClosed.splits _) mapped even cop
    (by simpa using φ.injective.ne hn) (by simpa only [map_add,map_natCast,map_ofNat,map_zero] using φ.injective.ne hb)
  rw [←map_root_slopes φ sf] at h
  apply φ.injective
  simpa only [map_sub,map_one,map_pow,map_add,map_natCast,map_ofNat] using h

private theorem odd_choose_sign {K : Type*} [Field K] {k : ℕ} (odd : Odd k) :
    (-1:K)^k.choose 2=(-1)^(k/2) := by
  have even : k-1=2*(k/2) := by obtain ⟨a,ha⟩ := odd; omega
  have coeff : k.choose 2=k*(k/2) := by
    rw [Nat.choose_two_right,even,show k*(2*(k/2))=k*(k/2)*2 by ring]
    simp
  rw [coeff,pow_mul,odd.neg_one_pow]

theorem digit_residue_obstruction {q k m : ℕ} [Fact q.Prime]
    (length : k=q*(m+1)+1) (odd : Odd k) (even : Even (q-1))
    (cop : (q-1).Coprime (m+2)) (hn : (m:ZMod q)+1≠0)
    (hb : (m:ZMod q)+2≠0) (ns : ¬IsSquare (signedDigit q k ((m:ZMod q)+1))) :
    residueObstruction q k := by
  intro K _ _ sf
  let ι := ZMod.castHom (dvd_refl q) K
  let f := descPochhammer K k - 1
  have pos : 0<k := by omega
  have deg : f.IsMonicOfDegree k := by
    simpa only [f,translatedGap,Nat.cast_zero,taylor_zero] using translated_degree K 0 pos
  have form : f=X*(auxiliaryCore K q)^(m+1)-1 := by
    simp only [f,length,first_prime_remainder ι,auxiliaryCore]
  have slopes := descend_characteristic_norm sf deg.monic (deg.natDegree_eq.symm ▸ odd) form
    even cop (by simpa using ι.injective.ne hn) (by simpa only [map_add,map_natCast,map_ofNat,map_zero] using ι.injective.ne hb)
  obtain ⟨z,hz⟩ := split_derivative_product sf deg.monic
  change (f.roots.map f.derivative.eval).prod=(-1)^f.natDegree.choose 2*z^2 at hz
  rw [slopes,deg.natDegree_eq,odd_choose_sign odd] at hz
  have actual : ((m:K)+2)^k=((m:K)+2)^(m+2) := by
    have fixed : ((m:K)+2)^q=(m:K)+2 := by
      change (frobenius K q) ((m:K)+2)=_
      rw [map_add,map_natCast,map_ofNat]
    rw [length,pow_succ,pow_mul,fixed,pow_succ _ (m+1)]
  have sqrt : z^2=ι (signedDigit q k ((m:ZMod q)+1)) := by
    simp only [signedDigit,map_mul,map_pow,map_neg,map_one,map_sub,map_add,map_natCast]
    rw [show (1:K)+((m:K)+1)=(m:K)+2 by ring,actual,hz,←mul_assoc,←mul_pow,
      neg_one_mul,neg_neg,one_pow,one_mul]
  exact ⟨z,nonsquare_root_moves odd ι ns sqrt⟩

#print axioms signedDigit
#print axioms descend_characteristic_norm
#print axioms digit_residue_obstruction
end
end Erdos478.PrimeLengthSieve
