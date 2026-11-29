import ThetaPrimitiveConductorTrace

/-! The harmonic mass of the two residue classes surviving odd-character orthogonality. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveHarmonicClasses
open Finset Real
noncomputable section

private theorem inject_sum {K d : ℕ} (hd : 0<d) (S : Finset ℕ) (f : ℕ → ℕ)
    (hi : Set.InjOn f S) (hpos : ∀ n∈S,0<f n) (hmax : ∀ n∈S,f n≤K)
    (hcost : ∀ n∈S,(n:ℝ)⁻¹≤(2/(d:ℝ))*(f n:ℝ)⁻¹) :
    ∑ n∈S,(n:ℝ)⁻¹≤2*(harmonic K:ℝ)/d := by
  have hs : S.image f⊆Icc 1 K := by
    intro a ha;obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨hpos n hn,hmax n hn⟩
  have hh : ∑ n∈S,(f n:ℝ)⁻¹≤(harmonic K:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => (x:ℝ)⁻¹) hs (by intros;positivity)
    rwa [sum_image hi] at h
  apply (sum_le_sum hcost).trans
  rw [←mul_sum];exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem plus {K d : ℕ} (hd : 0<d) :
    ∑ n∈(Ico 2 K).filter (fun n => d∣n-1),(n:ℝ)⁻¹≤2*(harmonic K:ℝ)/d := by
  let S := (Ico 2 K).filter (fun n => d∣n-1)
  let f := fun n : ℕ => (n-1)/d
  have eqn (n : ℕ) (hn : n∈S) : f n*d+1=n := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    have := (mem_Ico.mp h1).1
    dsimp [f];rw [Nat.div_mul_cancel h2];omega
  apply inject_sum hd S f
  · intro i hi j hj he;rw [←eqn i hi,←eqn j hj,he]
  · intro n hn; have := (mem_Ico.mp (mem_filter.mp hn).1).1
    by_contra! h;have he : f n=0 := by omega
    have := eqn n hn;rw [he] at this;omega
  · intro n hn;exact (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans (mem_Ico.mp (mem_filter.mp hn).1).2.le)
  · intro n hn
    have hn' := (mem_Ico.mp (mem_filter.mp hn).1).1
    have h := eqn n hn
    have hf : 0<f n := by
      by_contra! hh
      have he : f n=0 := by omega
      rw [he] at h;omega
    have e : (f n:ℝ)*d+1=n := by exact_mod_cast h
    have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hf' : 0<(f n:ℝ) := by exact_mod_cast hf
    have hd' : 0<(d:ℝ) := by exact_mod_cast hd
    field_simp
    nlinarith only [e,hp]

theorem minus {K d : ℕ} (hd : 0<d) :
    ∑ n∈(Ico 2 K).filter (fun n => d∣n+1),(n:ℝ)⁻¹≤2*(harmonic K:ℝ)/d := by
  let S := (Ico 2 K).filter (fun n => d∣n+1)
  let f := fun n : ℕ => (n+1)/d
  have eqn (n : ℕ) (hn : n∈S) : f n*d=n+1 := Nat.div_mul_cancel (mem_filter.mp hn).2
  have hf (n : ℕ) (hn : n∈S) : 0<f n := by
    have h := eqn n hn
    by_contra! hh;have he : f n=0 := by omega
    rw [he] at h;omega
  apply inject_sum hd S f
  · intro i hi j hj he
    have h := eqn i hi;rw [he,eqn j hj] at h;omega
  · exact hf
  · intro n hn;exact (Nat.div_le_self ..).trans ((mem_Ico.mp (mem_filter.mp hn).1).2)
  · intro n hn
    have hn' := (mem_Ico.mp (mem_filter.mp hn).1).1
    have e : (f n:ℝ)*d=n+1 := by exact_mod_cast eqn n hn
    have hp : (2:ℝ)≤n := by exact_mod_cast hn'
    have hf' : 0<(f n:ℝ) := by exact_mod_cast hf n hn
    have hd' : 0<(d:ℝ) := by exact_mod_cast hd
    field_simp
    nlinarith only [e,hp]

#print axioms plus
#print axioms minus
end
end Arxiv.«2501.03234».ThetaPrimitiveHarmonicClasses
