import ThetaHardyPrimeOrbitRows

/-! Finite prime-coordinate averages, including removal of the zero residue. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyPrimeOrbitMean
open ThetaHardyPrimeOrbitRows ThetaHardyTranslatedRows ThetaHardyAffineParity
open ThetaHardyPowerFunction ThetaHardyPowerPeriods ThetaHaarUnitLevel ThetaProfiniteUnits

def mean {p : ℕ} (hp : p.Prime) (f : (ZMod p)ˣ → ℝ) : ℝ := by
  let : Fact p.Prime := ⟨hp⟩
  exact (∑ v, f v)/((p:ℝ)-1)

lemma den {p : ℕ} (hp : p.Prime) : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)

lemma size {p : ℕ} [Fact p.Prime] : (Fintype.card (ZMod p)ˣ:ℝ)=(p:ℝ)-1 := by
  rw [ZMod.card_units_eq_totient,Nat.totient_prime Fact.out,Nat.cast_sub (Fact.out (p:=p.Prime)).one_le]
  norm_num

lemma mean_const {p : ℕ} (hp : p.Prime) (k : ℝ) : mean hp (fun _ => k)=k := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [mean,sum_const,card_univ,nsmul_eq_mul,size]
  field_simp [(den hp).ne']

lemma mean_mono {p : ℕ} (hp : p.Prime) {f g : (ZMod p)ˣ → ℝ} (h : ∀ v,f v ≤ g v) :
    mean hp f ≤ mean hp g := by
  let : Fact p.Prime := ⟨hp⟩
  exact div_le_div_of_nonneg_right (sum_le_sum fun v _ => h v) (den hp).le

lemma average_fresh {p : ℕ} [Fact p.Prime] (x : G) (f : ℕ → ℝ) :
    (∑ v : (ZMod p)ˣ, f (fresh p x v : ZMod p).val)=∑ t ∈ Ico 1 p,f t := by
  rw [ThetaDiagonal.sum_units]
  exact Equiv.sum_comp ((Equiv.mulRight (reduction p x)).trans (Equiv.inv _)) (fun w => f (w:ZMod p).val)

lemma balanced {p : ℕ} (hp : p.Prime) (ho : p%2=1) (x : G) :
    mean hp (fun v => test p (shift hp v*x))=0 := by
  let : Fact p.Prime := ⟨hp⟩
  have eq (v : (ZMod p)ˣ) : test p (shift hp v*x)= -(parity (fresh p x v : ZMod p).val:ℝ) := by
    rw [test,sign hp.one_lt]
    simp only [rowIndex,map_mul,at_p,fresh,Nat.cast_one,one_mul]
  simp only [mean,eq,sum_neg_distrib]
  rw [average_fresh x (fun n => (parity n:ℝ)),sum_Ico_eq_sub _ hp.one_le]
  have h : (∑ i ∈ range p,(parity i:ℝ))=1 := by exact_mod_cast range_parity ho
  rw [h,sum_range_one]
  norm_num [parity]

def corr {p : ℕ} (hp : p.Prime) (u c : ℕ) (x : G) :=
  mean hp fun v => cylindrical (u,p*c) (shift hp v*x)*test p (shift hp v*x)

lemma corr_bound {p : ℕ} (hp : p.Prime) (u c : ℕ) (x : G) : |corr hp u c x| ≤ 1 := by
  have h (v : (ZMod p)ˣ) : |cylindrical (u,p*c) (shift hp v*x)*test p (shift hp v*x)|=1 := by
    rw [abs_mul,show |cylindrical (u,p*c) (shift hp v*x)|=1 from abs_sign _ _,
      show |test p (shift hp v*x)|=1 from abs_sign _ _,one_mul]
  rw [abs_le]
  exact ⟨(mean_const hp (-1)).symm.trans_le (mean_mono hp (fun v => (abs_le.mp (h v).le).1)),
    (mean_mono hp (fun v => (abs_le.mp (h v).le).2)).trans_eq (mean_const hp 1)⟩

theorem correlation {p c u : ℕ} (hp : p.Prime) (ho : p%2=1) (hu : u%2=1) (hc : c%2=1)
    (huc : u.Coprime c) (hpc : p.Coprime c) (x : G) :
    |corr hp u c x-1/(u:ℝ)/c| ≤ ((u:ℝ)*(2*c+1)+2)/((p:ℝ)-1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero c := ⟨by omega⟩
  let f (t : ℕ) : ℝ := (parity (crt hpc u (old u c x) t):ℝ)*parity t
  have he : corr hp u c x=(∑ t ∈ Ico 1 p, f t)/((p:ℝ)-1) := by
    unfold corr mean
    simp only [signed hp hpc]
    rw [average_fresh x f]
  have hs := ThetaHardyCRTParityTest.conditional ho hu hc huc hpc (old u c x) _ (fun t _ => crt_spec hpc u (old u c x) t)
  change |(∑ i ∈ range p,f i)-(p:ℝ)/u/c|≤_ at hs
  have h0 : |f 0|=1 := by simp [f,parity,abs_pow]
  have op : 0<(u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have oc : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have hc1 : (1:ℝ)≤c := by exact_mod_cast (show 1≤c by omega)
  have hu1 : (1:ℝ)≤u := by exact_mod_cast (show 1≤u by omega)
  have delta : |1/(u:ℝ)/c|≤1 := by
    rw [abs_of_nonneg (by positivity),div_le_one oc]
    exact ((div_le_one op).mpr hu1).trans hc1
  rw [he,sum_Ico_eq_sub _ hp.one_le,sum_range_one,div_sub' (den hp).ne',abs_div,abs_of_pos (den hp)]
  apply div_le_div_of_nonneg_right _ (den hp).le
  rw [show (∑ i ∈ range p,f i)-f 0-((p:ℝ)-1)*(1/(u:ℝ)/c)=
    ((∑ i ∈ range p,f i)-(p:ℝ)/u/c)+(1/(u:ℝ)/c-f 0) by ring]
  have D : |1/(u:ℝ)/c-f 0| ≤ 2 := (abs_sub ..).trans (by linarith only [h0,delta])
  exact (abs_add_le ..).trans (add_le_add hs D)

#print axioms balanced
#print axioms corr_bound
#print axioms correlation
end Arxiv.«2501.03234».ThetaHardyPrimeOrbitMean
