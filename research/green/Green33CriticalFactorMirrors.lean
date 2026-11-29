import Green33CriticalMixedProfiles
import Green33ThinParitySlides

/-! Both factors reflect in a near factorization of prime-power inner
order whenever the opposite factor has cardinality prime to the base prime. -/
namespace Green33SparseReflection
open Finset Filter Green33TranslateOverlap Green33TotientObstruction Green33DifferenceMixing
open Green33ReflectedLayers Green33SingerBlockingLayers Green33ParitySlides
open scoped Classical Pointwise Topology

theorem power_factor_mirrors {v:ℕ+} (A C:Finset (ZMod v)) (full:A+C=univ)
    (e:ℕ) (excess:A.card*C.card=v.val+e)
    (sa:(e^3).choose 2*maxDifference A<A.card) (sc:(e^3).choose 2*maxDifference C<C.card)
    {p:ℕ} (prime:p.Prime) (n:ℕ) (power:v.val=p^n) (ha:¬p∣A.card) (hc:¬p∣C.card):
    ∃ s u:ZMod v,reflected A s ∧ reflected C u := by
  let _ : Fact p.Prime:=⟨prime⟩
  have torsion (x:ZMod v):p^n • x=0:=by rw [←power,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have size:A.card*C.card=Fintype.card (ZMod v)+e:=by simpa using excess
  obtain ⟨u,rc⟩:=sparse_factor_mirror A C full e n size sc (fun x _=>torsion x) ha
  obtain ⟨s,ra⟩:=sparse_factor_mirror C A (by rwa [add_comm]) e n (by rwa [Nat.mul_comm]) sa (fun x _=>torsion x) hc
  exact ⟨s,u,ra,rc⟩

private theorem layer_proper (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2))) :
    ∀ᶠ i in atTop,0<(A i).card ∧ (A i).card<(v i).val ∧ 0<(C i).card ∧ (C i).card<(v i).val := by
  obtain ⟨a,c⟩:=balance A C full critical
  filter_upwards [a.eventually_lt_const (by norm_num : (1:ℝ)<2), c.eventually_lt_const (by norm_num : (1:ℝ)<2),
    grow.eventually_ge_atTop 4,layers_scarce v A C grow full critical 0] with i ha hc large positive
  simp only [zero_mul] at positive
  have pos:0<Real.sqrt (v i:ℝ):=by positivity
  have root:(2:ℝ)≤Real.sqrt (v i:ℝ):=by rw [Real.le_sqrt (by norm_num) (by positivity)];norm_num;exact large
  have cap:2*Real.sqrt (v i:ℝ)≤(v i:ℝ):=by
    calc
      _≤Real.sqrt (v i:ℝ)*Real.sqrt (v i:ℝ):=mul_le_mul_of_nonneg_right root pos.le
      _=_:=Real.mul_self_sqrt (by positivity)
  rw [div_lt_iff₀ pos] at ha hc
  exact ⟨positive.1,by exact_mod_cast ha.trans_le cap,positive.2,by exact_mod_cast hc.trans_le cap⟩

theorem critical_prime_power_mirrors (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (R:ℕ) : ∀ᶠ i in atTop,∀ e≤R,(A i).card*(C i).card=(v i).val+e →
      ∀ (p n:ℕ),p.Prime → (v i).val=p^n → ¬p∣(A i).card → ¬p∣(C i).card →
        ∃ s u:ZMod (v i),reflected (A i) s ∧ reflected (C i) u := by
  filter_upwards [layers_scarce v A C grow full critical ((R^3).choose 2)] with i scarce
  intro e bound excess p n prime power ha hc
  have small: (e^3).choose 2≤(R^3).choose 2:=Nat.choose_le_choose _ (Nat.pow_le_pow_left bound 3)
  exact power_factor_mirrors _ _ (full_layers _ _ (full i)).1 e excess
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ small) scarce.1)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ small) scarce.2) prime n power ha hc

theorem critical_prime_mirrors (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (R:ℕ) : ∀ᶠ i in atTop,(v i).val.Prime → ∀ e≤R,(A i).card*(C i).card=(v i).val+e →
      ∃ s u:ZMod (v i),reflected (A i) s ∧ reflected (C i) u := by
  filter_upwards [critical_prime_power_mirrors v A C grow full critical R,layer_proper v A C grow full critical] with i mirrors size
  intro prime e few excess
  exact mirrors e few excess _ 1 prime (pow_one _).symm
    (fun h=>(not_le_of_gt size.2.1) (Nat.le_of_dvd size.1 h))
    (fun h=>(not_le_of_gt size.2.2.2) (Nat.le_of_dvd size.2.2.1 h))

#print axioms power_factor_mirrors
#print axioms critical_prime_power_mirrors
#print axioms critical_prime_mirrors
end Green33SparseReflection
