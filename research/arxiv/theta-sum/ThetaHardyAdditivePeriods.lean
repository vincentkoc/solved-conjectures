import ThetaFullVarianceTail
import ThetaPrimitiveTwist

/-! Fourier support of additive residue data with an upper bound on its individual moduli. -/
noncomputable section
open Finset Filter Topology Complex DirichletCharacter
namespace Arxiv.«2501.03234».ThetaHardyAdditivePeriods
open ThetaPeriodMeans (OnMod)
open ThetaVarianceExhaustion (transform)
open ThetaNaturalPrimeMeans (primeMean)

local instance (h : ℕ) : NeZero h.factorial := ⟨(Nat.factorial_pos _).ne'⟩

def bank (h : ℕ) (g : ℕ → ℕ → ℝ) (p : ℕ) := ∑ d∈Icc 1 h,g d p
def periodic (h : ℕ) (g : ℕ → ℕ → ℝ) := ∀ d∈Icc 1 h,OnMod d (g d)

lemma on_mod {h : ℕ} {g : ℕ → ℕ → ℝ} (hg : periodic h g) : OnMod h.factorial (bank h g) := by
  intro p
  apply sum_congr rfl
  intro d m
  exact ThetaPeriodMeans.onMod_lift (Nat.dvd_factorial (mem_Icc.mp m).1 (mem_Icc.mp m).2) (hg d m) p

lemma vanishes {P d : ℕ} [NeZero P] (hd : d∣P) (positive : 0<d)
    (χ : DirichletCharacter ℂ P) (miss : ¬χ.conductor∣d) {g : ℕ → ℝ} (hg : OnMod d g) :
    transform P g χ=0 := by
  let : NeZero d := ⟨positive.ne'⟩
  have val (u : (ZMod P)ˣ) : (ZMod.unitsMap hd u:ZMod d).val=(u:ZMod P).val%d := by
    rw [ZMod.unitsMap_val,←ZMod.natCast_zmod_val (u:ZMod P),ZMod.cast_natCast hd,ZMod.val_natCast,ZMod.natCast_zmod_val]
  have z := ThetaPrimitiveTwist.missing_conductor χ (dvd_refl P) hd miss (fun a => (g (a:ZMod d).val:ℂ))
  have periodic_value (n : ℕ) : g (n%d)=g n := hg n
  simp only [changeLevel_self,val,periodic_value] at z
  unfold transform
  rw [show (∑ u : (ZMod P)ˣ,(g (u:ZMod P).val:ℂ)*χ (u:ZMod P))=0 by simpa only [mul_comm] using z,zero_div]

theorem support {h : ℕ} {g : ℕ → ℕ → ℝ} (hg : periodic h g) (χ : DirichletCharacter ℂ h.factorial)
    (hi : h<χ.conductor) : transform h.factorial (bank h g) χ=0 := by
  classical
  have eq : transform h.factorial (bank h g) χ=∑ d∈Icc 1 h,transform h.factorial (g d) χ := by
    unfold transform bank
    simp only [ofReal_sum,sum_mul,←sum_div]
    rw [sum_comm]
  rw [eq]
  apply sum_eq_zero
  intro d m
  obtain ⟨pos,lo⟩ := mem_Icc.mp m
  exact vanishes (Nat.dvd_factorial pos lo) pos χ (fun dvd => hi.not_ge ((Nat.le_of_dvd pos dvd).trans lo)) (hg d m)

lemma replace {f g : ℕ → ℝ} {v : ℝ} (eq : ∀ᶠ p : ℕ in atTop,p.Prime → f p=g p)
    (lim : Tendsto (primeMean g) atTop (𝓝 v)) : Tendsto (primeMean f) atTop (𝓝 v) := by
  have diff : Tendsto (primeMean (fun p => f p-g p)) atTop (𝓝 0) := by
    apply ThetaNaturalPrimeMeans.prime_mean_of_convergence
    intro ε he
    filter_upwards [eq] with p e pr
    simpa only [e pr,sub_self,abs_zero] using he
  have a := diff.add lim
  rw [zero_add] at a
  apply a.congr
  intro X
  unfold primeMean
  rw [←add_div,←sum_add_distrib]
  simp

end Arxiv.«2501.03234».ThetaHardyAdditivePeriods
#print axioms Arxiv.«2501.03234».ThetaHardyAdditivePeriods.support
