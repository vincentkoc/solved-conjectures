import ThetaPrimeSummandSpectrum
import ThetaPrimePowerDigit

/-! The averaged residual needs precisely one residue digit at each odd prime.
The same threshold governs prime-mean and all-odd-target approximation. -/
namespace Arxiv.«2501.03234».ThetaTernaryModelPeriods
open Filter Finset Real ThetaNaturalPrimeMeans ThetaPeriodMeans ThetaCharacterPrimeMeans
open ThetaPrimeTargetSummands ThetaTernaryResidualProfile ThetaPrimeSummandSpectrum
open ThetaPrimitiveSpectrum ThetaTernaryPeriodicSpectrum ThetaTernaryPeriodicBias ThetaDirichletRows
open scoped Topology
noncomputable section
local instance (k : ℕ) : NeZero k.factorial := ⟨(Nat.factorial_pos k).ne'⟩

def MeanPeriods (m : ℕ → ℕ) (f : ℕ → ℝ) := ∀ ε : ℝ,0<ε → ∀ᶠ j : ℕ in atTop,
  ∃ g : ℕ → ℝ,OnMod (m j) g ∧ ∀ᶠ X : ℕ in atTop,primeMean (fun p => |f p-g p|) X≤ε

def UniformPeriods (m : ℕ → ℕ) (f : ℕ → ℝ) := ∀ ε : ℝ,0<ε → ∀ᶠ j : ℕ in atTop,
  ∃ g : ℕ → ℝ,OnMod (m j) g ∧ ∀ᶠ n : ℕ in atTop,Odd n → |f n-g n|≤ε

theorem mean_of_uniform {m f} (h : UniformPeriods m f) : MeanPeriods m f := by
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε)] with j ⟨g,hg,ha⟩
  refine ⟨g,hg,?_⟩
  have he := ThetaPrimeMarkTransfer.eventual (f:=fun p => |f p-g p|) (g:=fun _ => (0:ℝ)) (half_pos hε) (by
    filter_upwards [ha,eventually_gt_atTop (2:ℕ)] with n hn hn₂ hp
    simpa only [sub_zero,abs_abs] using hn (hp.odd_of_ne_two (by omega)))
  filter_upwards [he] with X hx
  have hz : primeMean (fun _ => (0:ℝ)) X=0 := by simp [primeMean]
  rw [hz,sub_zero] at hx
  exact (le_abs_self _).trans (by simpa only [show 2*(ε/2)=ε by ring] using hx)

theorem digit_gap {θ : ℝ} (h : Models θ) (hAP : ProgressionMangoldt)
    {p : ℕ} (hp : p.Prime) (ho : p≠2) :
    ∃ δ : ℝ,0<δ ∧ ∀ M : ℕ,0<M → ¬p∣M → ∀ g : ℕ → ℝ,OnMod M g →
      ∀ᶠ X : ℕ in atTop,δ<primeMean (fun n => |summand θ n residual-g n|) X := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨χ,hχ,hodd⟩ : ∃ χ : DirichletCharacter ℂ p,χ.IsPrimitive ∧ χ.Odd := by
    have H := ThetaPrimePowerDigit.exists_primitive_odd hp ho 0
    rwa [show p^(0+1)=p by simp] at H
  have hpodd := hp.odd_of_ne_two ho
  obtain ⟨hF,hval⟩ := spectrum χ hχ hp.one_lt hAP
  rw [if_pos hpodd] at hF hval
  have hv := mul_ne_zero (factor_ne p) (hval.mpr ⟨hpodd,hodd⟩)
  have hpos := norm_pos_iff.mpr hv
  have ht := ThetaPrimeSummandSpectrum.transfer χ hχ hp.squarefree h hAP hF
  refine ⟨‖factor p*coefficient χ‖/2,half_pos hpos,?_⟩
  intro M hM hmiss g hg
  let : NeZero M := ⟨hM.ne'⟩
  have hh := ht.sub (blind_limit χ (by rwa [show χ.conductor=p from hχ]) hAP hg)
  rw [sub_zero] at hh
  filter_upwards [hh.norm.eventually_const_lt (half_lt_self hpos)] with X hX
  exact hX.trans_le (ThetaTernaryConductorLoss.compare χ _ _ X)

private def representative (m r : ℕ) := by
  classical
  exact if h : ∃ n : ℕ,Odd n ∧ n%m=r then Classical.choose h else 1

private theorem rep_spec {m n : ℕ} (hn : Odd n) :
    Odd (representative m (n%m)) ∧ representative m (n%m)%m=n%m := by
  have h : ∃ v : ℕ,Odd v ∧ v%m=n%m := ⟨n,hn,rfl⟩
  simpa only [representative,dif_pos h] using Classical.choose_spec h

theorem uniform_of_digits {m : ℕ → ℕ} {θ : ℝ} (h : Models θ)
    (hd : ∀ p : ℕ,p.Prime → p≠2 → ∀ᶠ j : ℕ in atTop,p∣m j) :
    UniformPeriods m (fun n => summand θ n residual) := by
  intro ε hε
  obtain ⟨k,g,_,_,_,ha⟩ := h (ε/2) (half_pos hε)
  let s := k.factorial.primeFactors.erase 2
  have hdiv (p : ℕ) (hp : p∈s) := hd p (Nat.mem_primeFactors.mp (mem_erase.mp hp).2).1 (mem_erase.mp hp).1
  filter_upwards [(eventually_all_finset s).mpr hdiv] with j hj
  let v := fun n => image k.factorial g (representative (m j) (n%m j))
  refine ⟨v,fun n => by simp [v],?_⟩
  filter_upwards [ha] with n hn hodd
  have H := rep_spec (m:=m j) hodd
  have he : v n=image k.factorial g n := by
    apply ThetaTernarySquarefreeRows.row
    intro p hp hpdiv
    simp only [map_natCast]
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    by_cases h₂ : p=2
    · subst p;exact (Nat.odd_iff.mp H.1).trans (Nat.odd_iff.mp hodd).symm
    · have hp' := Nat.mem_primeFactors.mpr ⟨hp,hpdiv,(Nat.factorial_pos k).ne'⟩
      exact Nat.ModEq.of_dvd (hj p (mem_erase.mpr ⟨h₂,hp'⟩)) H.2
  rw [he]
  simpa only [show 2*(ε/2)=ε by ring] using hn hodd

theorem necessary {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) {θ : ℝ} (h : Models θ) (hAP : ProgressionMangoldt)
    (hw : MeanPeriods m (fun n => summand θ n residual)) :
    ∀ p : ℕ,p.Prime → p≠2 → ∀ᶠ j : ℕ in atTop,p∣m j := by
  intro p hp ho
  obtain ⟨δ,hδ,H⟩ := digit_gap h hAP hp ho
  filter_upwards [hw δ hδ] with j ⟨g,hg,he⟩
  by_contra hmiss
  exact (he.and (H (m j) (hm j) hmiss g hg)).exists.elim fun _ hX => hX.2.not_ge hX.1

theorem criterion {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) {θ : ℝ} (h : Models θ) (hAP : ProgressionMangoldt) :
    (MeanPeriods m (fun n => summand θ n residual) ↔
      ∀ p : ℕ,p.Prime → p≠2 → ∀ᶠ j : ℕ in atTop,p∣m j) ∧
    (UniformPeriods m (fun n => summand θ n residual) ↔
      ∀ p : ℕ,p.Prime → p≠2 → ∀ᶠ j : ℕ in atTop,p∣m j) := by
  exact ⟨⟨necessary hm h hAP,fun hd => mean_of_uniform (uniform_of_digits h hd)⟩,
    ⟨fun hu => necessary hm h hAP (mean_of_uniform hu),uniform_of_digits h⟩⟩

#print axioms mean_of_uniform
#print axioms digit_gap
#print axioms uniform_of_digits
#print axioms necessary
#print axioms criterion
end
end Arxiv.«2501.03234».ThetaTernaryModelPeriods
