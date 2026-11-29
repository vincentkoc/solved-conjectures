import Green33CosetPrimitiveCounts
import Green33TailEnergy

/-! An index held fixed while the ambient order grows may be realized
by any injection of the corresponding cyclic coordinate group. -/
namespace Green33Primitive
open Finset Filter
open scoped Pointwise Classical Topology

def errorBudget (q k:ℕ):ℕ:=k^2+2*k-2*q

theorem fits (q k:ℕ):k^2+2*k≤2*q+errorBudget q k:=by dsimp [errorBudget];omega

theorem budget_vanishes {ι:Type} {l:Filter ι} (q:ι→ℕ+) (k:ι→ℕ)
    (grow:Tendsto (fun i=>(q i).val) l atTop)
    (crit:Tendsto (fun i=>(k i:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i=>(errorBudget (q i) (k i):ℝ)/(q i:ℝ)) l (𝓝 0) := by
  obtain ⟨lin,quad⟩:=Green33TailEnergy.card_limits q k grow crit
  have raw:Tendsto (fun i=>((k i:ℝ)^2+2*k i-2*(q i:ℝ))/(q i:ℝ)) l (𝓝 0):=by
    have eq (i:ι):((k i:ℝ)^2+2*k i-2*(q i:ℝ))/(q i:ℝ)=(k i:ℝ)^2/(q i:ℝ)+2*((k i:ℝ)/(q i:ℝ))-2:=by
      field_simp [show (q i:ℝ)≠0 by positivity]
    simp_rw [eq];simpa using (quad.add (lin.const_mul 2)).sub_const 2
  apply squeeze_zero (fun i=>by positivity) _ (by simpa using raw.abs)
  intro i
  dsimp only [errorBudget]
  by_cases h:2*(q i).val≤(k i)^2+2*k i
  · push_cast [Nat.cast_sub h]
    exact le_abs_self _
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div];exact abs_nonneg _

theorem critical_coset_size {ι:Type} {l:Filter ι} (q N:ι→ℕ+) (d:ℕ+) (index:∀ i,(q i).val=d.val*(N i).val)
    (D:∀ i,Finset (ZMod (q i))) (full:∀ i,D i+D i=univ)
    (f:∀ i,ZMod (N i)→+ZMod (q i)) (inj:∀ i,Function.Injective (f i)) (c:∀ i,ZMod (q i))
    (grow:Tendsto (fun i=>(q i).val) l atTop)
    (crit:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i=>((cosetLayer (f i) (c i) (D i)).card:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2/(d:ℝ))) := by
  let a (i:ι):ℝ:=(cosetLayer (f i) (c i) (D i)).card
  let k (i:ι):ℝ:=(D i).card
  let B (i:ι):ℝ:=errorBudget (q i) (D i).card
  have pos (i:ι):0<(N i:ℝ):=by positivity
  have qpos (i:ι):0<(q i:ℝ):=by positivity
  have idx (i:ι):(q i:ℝ)=(d:ℝ)*(N i:ℝ):=by exact_mod_cast index i
  have sqrt_lim:Tendsto (fun i=>Real.sqrt (B i)/Real.sqrt (q i)) l (𝓝 0):=by
    have e:=budget_vanishes q (fun i=>(D i).card) grow crit
    simpa only [Real.sqrt_div' _ (qpos _).le,Real.sqrt_zero,B] using e.sqrt
  have point (i:ι):|(d:ℝ)*a i-k i|≤(d:ℝ)*Real.sqrt (B i):=by
    have bound (ξ:AddChar (ZMod (q i)) ℂ) (ne:ξ≠0):‖∑ a∈D i,ξ a‖≤Real.sqrt (B i):=by
      have b:=Green33Fourier.character_norm_sq_bound (D i) (full i) ξ ne
      rw [ZMod.card] at b
      have h:(k i)^2+2*k i≤2*(q i:ℝ)+B i:=by
        dsimp only [k,B];exact_mod_cast fits (q i).val (D i).card
      apply Real.le_sqrt_of_sq_le;dsimp only [k] at h;linarith only [b,h]
    have e:=coset_size_bound (D i) (Real.sqrt (B i)) (f i) (inj i) (c i) (Real.sqrt_nonneg _) bound
    rw [ZMod.card,ZMod.card,idx] at e
    change |(d:ℝ)*(N i:ℝ)*a i-(N i:ℝ)*k i|≤_ at e
    rw [show (d:ℝ)*(N i:ℝ)*a i-(N i:ℝ)*k i=(N i:ℝ)*((d:ℝ)*a i-k i) from by ring,
        abs_mul,abs_of_pos (pos i),mul_comm (d:ℝ) (N i:ℝ),mul_assoc] at e
    exact le_of_mul_le_mul_left e (pos i)
  have err:Tendsto (fun i=>((d:ℝ)*a i-k i)/Real.sqrt (q i)) l (𝓝 0):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply squeeze_zero (fun i=>by positivity) _ (by simpa using sqrt_lim.const_mul (d:ℝ))
    intro i;simpa only [mul_div_assoc] using div_le_div_of_nonneg_right (point i) (Real.sqrt_nonneg _)
  have total:=(err.add crit).div_const (d:ℝ)
  simp only [zero_add] at total
  apply total.congr;intro i
  change (((d:ℝ)*a i-k i)/Real.sqrt (q i)+k i/Real.sqrt (q i))/(d:ℝ)=a i/Real.sqrt (q i)
  field_simp [show (d:ℝ)≠0 by positivity,(Real.sqrt_pos.mpr (qpos i)).ne'];ring

#print axioms fits
#print axioms budget_vanishes
#print axioms critical_coset_size
end Green33Primitive
