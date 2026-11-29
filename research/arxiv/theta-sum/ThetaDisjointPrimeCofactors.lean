import ThetaPrimeMultipleTails

/-! Distinct contributions from bounded cofactors of omitted large primes. -/
namespace Arxiv.«2501.03234».ThetaDisjointPrimeCofactors
open Finset Filter Topology Real ThetaAllConductorEnergy ThetaConductorTailMeanTransfer
open ThetaPrimeDivisibleMass ThetaPrimeAmplitudeLimit ThetaPrimeMultipleTails
noncomputable section

def lost (m q : ℕ) := if q∣m then 0 else energy q
def missing (m : ℕ) := ∑' q : ℕ,lost m q
def captured (D p : ℕ) := ∑ n∈Icc 1 D,energy (n*p)
def sectionSum (D : ℕ) := ∑ n∈Icc 1 D,cofactor n

theorem lost_nonneg (m q : ℕ) : 0 ≤ lost m q := by unfold lost;split <;> simp [energy_nonneg]
theorem lost_summable (m : ℕ) : Summable (lost m) := by
  apply ThetaConductorModelMean.tail.1.of_nonneg_of_le (lost_nonneg m)
  intro q;unfold lost;split <;> simp [energy_nonneg]

theorem section_limit : Tendsto sectionSum atTop (𝓝 constantSum) := by
  have H := ThetaPrimeDivisibleMass.summable.hasSum.tendsto_sum_nat
  apply (H.comp (tendsto_add_atTop_nat 1)).congr (fun D => ?_)
  have E : insert 0 (Icc 1 D)=range (D+1) := by ext n;simp;omega
  change ∑ n∈range (D+1),cofactor n=sectionSum D
  rw [←E,sum_insert (by simp)]
  simp [sectionSum,cofactor]

theorem fixed (D : ℕ) : Tendsto (fun p : ℕ => (p:ℝ)^2*captured D p) primes (𝓝 (sectionSum D)) := by
  have H (n : ℕ) : Tendsto (fun p : ℕ => (p:ℝ)^2*energy (n*p)) primes (𝓝 (cofactor n)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have d : 0<ε/2 := by positivity
    filter_upwards [rows d] with p hp
    rw [Real.dist_eq]
    have le : (1:ℝ)/(n:ℝ)^2 ≤ 1 := by cases n with
      | zero => norm_num
      | succ n => apply (div_le_one (by positivity)).mpr;norm_cast;exact Nat.one_le_pow _ _ (by omega)
    exact ((hp n).trans (mul_le_of_le_one_right d.le le)).trans_lt (by linarith)
  simpa only [captured,mul_sum,sectionSum] using tendsto_finsetSum (Icc 1 D) (fun n _ => H n)

theorem finite {m D : ℕ} (s : Finset ℕ) (hs : ∀ p∈s,p.Prime ∧ D<p ∧ ¬p∣m) :
    ∑ p∈s,captured D p ≤ missing m := by
  classical
  let box := s×ˢIcc 1 D
  let g := fun u : ℕ×ℕ => u.2*u.1
  have inj : Set.InjOn g box := by
    rintro ⟨p,n⟩ h ⟨r,k⟩ v e
    obtain ⟨hp,hn⟩ := mem_product.mp h;obtain ⟨hr,hk⟩ := mem_product.mp v
    obtain ⟨P,pl,_⟩ := hs p hp;obtain ⟨R,_,_⟩ := hs r hr
    change n*p=k*r at e
    have d : p∣k*r := e ▸ dvd_mul_left p n
    have ne : ¬p∣k := fun h => (not_le.mpr ((mem_Icc.mp hk).2.trans_lt pl)) (Nat.le_of_dvd (mem_Icc.mp hk).1 h)
    have eq := (Nat.prime_dvd_prime_iff_eq P R).mp ((P.dvd_mul.mp d).resolve_left ne)
    subst r
    have nk := Nat.eq_of_mul_eq_mul_right P.pos e
    cases nk;rfl
  have val (u : ℕ×ℕ) (hu : u∈box) : lost m (g u)=energy (g u) := by
    have p := hs u.1 (mem_product.mp hu).1
    exact if_neg (fun d => p.2.2 ((dvd_mul_left u.1 u.2).trans d))
  have L := (lost_summable m).sum_le_tsum (box.image g) (fun q _ => lost_nonneg m q)
  rw [sum_image inj,sum_congr rfl val] at L
  simpa only [box,g,sum_product,captured,missing] using L

#print axioms section_limit
#print axioms fixed
#print axioms finite
end
end Arxiv.«2501.03234».ThetaDisjointPrimeCofactors
