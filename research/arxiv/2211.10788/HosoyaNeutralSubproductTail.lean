import HosoyaGoldenOrbitSquareRigidity
import HosoyaGoldenQuadraticBank
import HosoyaMixedAmplitudeDeterminant
import HosoyaMixedParityLeadingTerm

/-! A nonempty parity-neutral mixed bank has no square product beyond a fixed start. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open HosoyaRadicalClasses Polynomial Filter
noncomputable section

def windowProduct (A : Finset Site) (start : ℕ) := ∏ i ∈ A,i.1.value (i.2+start)

def siteBank (A : Finset Site) (e : ℕ) :=
  bankPoly A (siteAmp e) (fun i => star (siteAmp e i))

theorem bank_values (A : Finset Site) (e n : ℕ) :
    (siteBank A e).eval (orbit n)=(windowProduct A (e+2*n):Golden)*(orbit n)^A.card := by
  have one (i : Site) : (quad (siteAmp e i) (star (siteAmp e i))).eval (orbit n)=
      (i.1.value (i.2+(e+2*n)):Golden)*orbit n := by
    rw [←Nat.add_assoc,binet_site,←star_pow]
    change (quad (siteAmp e i) (star (siteAmp e i))).eval (orbit n)=
      (siteAmp e i*orbit n+star (siteAmp e i)*star (orbit n))*orbit n
    rw [star_orbit]
    simp only [quad,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    field_simp [orbit_ne]
  simp only [siteBank,bankPoly,eval_prod,one,Finset.prod_mul_distrib,Finset.prod_const,
    windowProduct,Nat.cast_prod]

theorem neutral_parity_tail (A : Finset Site) (ha : A.Nonempty) (neutral : Neutral A) (e : ℕ) :
    ∀ᶠ n in atTop, ¬IsSquare (windowProduct A (e+2*n)) := by
  obtain ⟨r,card,a,pos,lead⟩ := parity_lead A neutral e
  have rp : 0<r := by have := Finset.card_pos.mpr ha;omega
  have an (i : Site) : siteAmp e i≠0 := fun h => by simpa [h] using site_pos i e
  have bn (i : Site) : star (siteAmp e i)≠0 := star_ne_zero.mpr (an i)
  have deg : (siteBank A e).natDegree=4*r := by rw [siteBank,bank_degree _ _ _ (fun i _ => an i),card];omega
  have lc : (siteBank A e).leadingCoeff=a^2 := by
    rw [siteBank,bank_lc _ _ _ (fun i _ => an i),lead]
  have no := bank_nonsquare A ha _ _ (fun i _ => an i) (fun i _ => bn i)
    (fun i _ j _ ij => coefficient_det e i j ij)
  filter_upwards [avoids_orbit_squares rp deg pos lc no] with n hn
  rintro ⟨y,hy⟩
  apply hn y
  rw [bank_values,card,hy,Nat.cast_mul,pow_two]

theorem neutral_tail (A : Finset Site) (ha : A.Nonempty) (neutral : Neutral A) :
    ∀ᶠ n in atTop, ¬IsSquare (windowProduct A n) := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (neutral_parity_tail A ha neutral 0)
  obtain ⟨v,hv⟩ := eventually_atTop.mp (neutral_parity_tail A ha neutral 1)
  filter_upwards [eventually_ge_atTop (2*(u+v))] with n hn
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n=0+2*k by omega]
    exact hu k (by omega)
  · rw [show n=1+2*k by omega]
    exact hv k (by omega)

theorem all_neutral_tail (A : Finset Site) :
    ∀ᶠ n in atTop, ∀ B ⊆ A, B.Nonempty → Neutral B → ¬IsSquare (windowProduct B n) := by
  simp_rw [←Finset.mem_powerset]
  apply (eventually_all_finset A.powerset).mpr
  intro B _
  by_cases yes : B.Nonempty ∧ Neutral B
  · filter_upwards [neutral_tail B yes.1 yes.2] with n h _ _
    exact h
  · exact Eventually.of_forall (fun _ h g => (yes ⟨h,g⟩).elim)

#print axioms neutral_tail
#print axioms all_neutral_tail
end
end Arxiv.«2211.10788».HosoyaMixedRank
