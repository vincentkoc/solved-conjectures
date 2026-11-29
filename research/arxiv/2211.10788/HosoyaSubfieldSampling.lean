import HosoyaComplexFrequencyClasses

/-! A uniform sampling step places all parallel frequency ratios in a given subfield. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Finset
noncomputable section
variable {K : Type*} [Field K]

private theorem sample_ratios {ι : K →+* ℂ} (t : K) (tp : t≠0)
    (s : Finset ℂ) (nz : ∀ a∈s, a≠0) :
    ∃ D : ℕ, 0<D ∧ ∀ a∈s, ∀ b∈s,
      logClass a-logClass b ∈ Submodule.span ℚ {logClass (ι t)} →
      ∃ y : K, ι y=(a/b)^D := by
  classical
  let pairs := s.product s
  have witness (p : ℂ × ℂ) : ∃ n : ℕ, 0<n ∧ (p∈pairs →
      logClass p.1-logClass p.2 ∈ Submodule.span ℚ {logClass (ι t)} →
      ∃ z : K, ι z=(p.1/p.2)^n) := by
    by_cases ok : p∈pairs ∧ logClass p.1-logClass p.2 ∈ Submodule.span ℚ {logClass (ι t)}
    · obtain ⟨ha,hb⟩ := mem_product.mp ok.1
      have inv : logClass p.2⁻¹ = -logClass p.2 := by
        simpa using logClass_zpow (nz _ hb) (-1)
      have dif : logClass (p.1/p.2) = logClass p.1-logClass p.2 := by
        rw [div_eq_mul_inv,logClass_mul (nz _ ha) (inv_ne_zero (nz _ hb)),inv,sub_eq_add_neg]
      obtain ⟨n,np,j,ej⟩ := power_relation_of_span (div_ne_zero (nz _ ha) (nz _ hb))
        ((map_ne_zero ι).mpr tp) (dif ▸ ok.2)
      exact ⟨n,np,fun _ _ => ⟨t^j,by rw [map_zpow₀,ej]⟩⟩
    · exact ⟨1,by decide,fun h rel => (ok ⟨h,rel⟩).elim⟩
  choose step pos solve using witness
  let D := ∏ p∈pairs, step p
  refine ⟨D,prod_pos (fun p _ => pos p),?_⟩
  intro a ha b hb rel
  have ab : (a,b)∈pairs := mem_product.mpr ⟨ha,hb⟩
  obtain ⟨z,hz⟩ := solve (a,b) ab rel
  obtain ⟨c,hc⟩ := dvd_prod_of_mem step ab
  change D=step (a,b)*c at hc
  exact ⟨z^c,by rw [map_pow,hc,pow_mul,hz]⟩

theorem subfield_sampling_step {ι : K →+* ℂ} (t : K) (tp : t≠0)
    (s : Finset ℂ) (nz : ∀ a∈s, a≠0) :
    ∃ D : ℕ, 0<D ∧ Set.InjOn logClass (↑(s.image (fun a => a^D)) : Set ℂ) ∧
      ∀ a∈s, ∀ b∈s, logClass (a^D)-logClass (b^D) ∈ Submodule.span ℚ {logClass (ι t)} →
        ∃ y : K, ι y=a^D/b^D := by
  classical
  obtain ⟨N,np,inj⟩ := common_frequency_power s nz
  obtain ⟨M,mp,ratios⟩ := sample_ratios (ι:=ι) t tp s nz
  let D := N*M
  have dp : 0<D := Nat.mul_pos np mp
  have qd : (D:ℚ)≠0 := by exact_mod_cast dp.ne'
  have cancel (x : FrequencySpace) : (D:ℚ)⁻¹ • (D • x)=x := by
    rw [←Nat.cast_smul_eq_nsmul ℚ,smul_smul,inv_mul_cancel₀ qd,one_smul]
  refine ⟨D,dp,?_,?_⟩
  · intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [logClass_pow (nz _ ha),logClass_pow (nz _ hb)] at eq
    have base : logClass a=logClass b := by
      simpa only [cancel] using congrArg (fun v : FrequencySpace => (D:ℚ)⁻¹ • v) eq
    have first := inj (mem_image_of_mem (fun z => z^N) ha) (mem_image_of_mem (fun z => z^N) hb)
      (by simp only [logClass_pow (nz _ ha),logClass_pow (nz _ hb),base])
    simpa only [D,pow_mul] using congrArg (fun z : ℂ => z^M) first
  · intro a ha b hb rel
    rw [logClass_pow (nz _ ha),logClass_pow (nz _ hb),←smul_sub] at rel
    have src : logClass a-logClass b ∈ Submodule.span ℚ {logClass (ι t)} := by
      simpa only [cancel] using (Submodule.span ℚ {logClass (ι t)}).smul_mem (D:ℚ)⁻¹ rel
    obtain ⟨z,hz⟩ := ratios a ha b hb src
    refine ⟨z^N,?_⟩
    rw [map_pow,hz,←pow_mul,div_pow,Nat.mul_comm M N]

#print axioms subfield_sampling_step
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
