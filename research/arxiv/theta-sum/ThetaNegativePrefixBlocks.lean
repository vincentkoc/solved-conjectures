import ThetaNegativePrefixCount

/-! A one-sided cotangent block estimate in terms of the number of arithmetic parity deficits. -/
namespace Arxiv.«2501.03234».ThetaNegativePrefixBlocks
open Finset Real ThetaCotangentTriangle ThetaShortReciprocalBlocks ThetaReciprocalCutoff ThetaResonantBlock
open ThetaNegativePrefixCount
noncomputable section

def threshold (i : ℕ) : ℝ := (2:ℝ)^i/(16384*((i:ℝ)+1))

def charge (p i : ℕ) [Fact p.Prime] : ℝ :=
  (∑ k∈range (stop p i), (column p (2^i) (stop p i) k (threshold i):ℝ)/((k:ℝ)+1))/(2:ℝ)^i

theorem tile_lower {p : ℕ} [Fact p.Prime] (i : ℕ) :
    -tile p i ≤ (p:ℝ)/4096+2*p*charge p i := by
  let J := 2^i
  let N := stop p i
  let R := (2:ℝ)^i
  let T := threshold i
  let C := fun k => (column p J N k T:ℝ)
  let W := fun k => ∑ j∈Ico (max J (k+1)) N,w p j*sgn p j k
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hR : 0<R := pow_pos (by norm_num) _
  have hT : 0≤T := by dsimp [T,threshold];positivity
  have hN : N≤p/2 := min_le_left ..
  have hJ : (J:ℝ)=R := by simp [J,R]
  have hcol (k : ℕ) (hk : k∈range N) :
      w p k*(-W k) ≤ (p:ℝ)/R*((w p k)*T+(p:ℝ)*(C k/((k:ℝ)+1))) := by
    have h₀ : 0≤w p k := by dsimp [w];apply (weight_pos (by omega) (by have := mem_range.mp hk;omega)).le
    have h := weighted_column (J:=J) (k:=k) hN hT
    change -(T+C k)*((p:ℝ)/(J+1)) ≤ W k at h
    have hkW : w p k ≤ (p:ℝ)/((k:ℝ)+1) := by
      apply (weight_le (by omega) (by have := mem_range.mp hk;omega)).trans
      gcongr
      push_cast;linarith
    have h₁ : -W k ≤ (T+C k)*((p:ℝ)/R) := by
      apply (show -W k≤(T+C k)*(p/(J+1)) by linarith only [h]).trans
      apply mul_le_mul_of_nonneg_left _ (add_nonneg hT (Nat.cast_nonneg _))
      gcongr
      linarith only [hJ]
    calc _ ≤ w p k*((T+C k)*(p/R)) := mul_le_mul_of_nonneg_left h₁ h₀
         _ = (p:ℝ)/R*(w p k*T+w p k*C k) := by ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ (div_nonneg hp.le hR.le)
           apply add_le_add le_rfl
           calc _ ≤ ((p:ℝ)/((k:ℝ)+1))*C k := mul_le_mul_of_nonneg_right hkW (Nat.cast_nonneg _)
                _ = _ := by ring
  have heq : -tile p i=2/(p:ℝ)*∑ k∈range N,w p k*(-W k) := by
    simp only [tile,block,transpose_tail,mul_neg,sum_neg_distrib,J,N,W]
  have hd := sum_le_sum hcol
  rw [←mul_sum,sum_add_distrib,←sum_mul,←mul_sum] at hd
  have hw := mul_le_mul_of_nonneg_right (weight_mass (p:=p) hN) hT
  change (∑ k∈range N,w p k)*T≤(p:ℝ)*harmonic N*T at hw
  have hsum := hd.trans (mul_le_mul_of_nonneg_left (add_le_add hw (le_refl _)) (div_nonneg hp.le hR.le))
  have hhh : (harmonic N:ℝ)≤2*((i:ℝ)+1) := by
    have hn : 0<N := lt_min (Nat.div_pos (Fact.out : p.Prime).two_le (by decide)) (by positivity)
    have hle : (N:ℝ)≤(2:ℝ)^(i+1) := by exact_mod_cast min_le_right (p/2) (2^(i+1))
    have hl := log_le_log (by exact_mod_cast hn) hle
    rw [log_pow,Nat.cast_succ] at hl
    nlinarith only [harmonic_le_one_add_log N,hl,Nat.cast_nonneg (α:=ℝ) i,
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : 0≤(i:ℝ)+1)]
  have hcost : 2*(p:ℝ)/R*((harmonic N:ℝ)*T)≤p/4096 := by
    calc _ ≤ 2*(p:ℝ)/R*(2*((i:ℝ)+1)*T) := by gcongr
         _ = (p:ℝ)/4096 := by dsimp [T,threshold,R];field_simp;ring
  rw [heq]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤2/(p:ℝ))).trans
  change 2/(p:ℝ)*(p/R*(p*harmonic N*T+p*∑ k∈range N,C k/((k:ℝ)+1))) ≤
    p/4096+2*p*((∑ k∈range N,C k/((k:ℝ)+1))/R)
  have hid : 2/(p:ℝ)*(p/R*(p*harmonic N*T+p*∑ k∈range N,C k/((k:ℝ)+1))) =
    2*(p:ℝ)/R*((harmonic N:ℝ)*T)+2*p*((∑ k∈range N,C k/((k:ℝ)+1))/R) := by field_simp
  rw [hid];linarith only [hcost]

#print axioms tile_lower
end
end Arxiv.«2501.03234».ThetaNegativePrefixBlocks
