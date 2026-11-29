import Green33ParityCenterAlignment
import Green33ThinFactorSymmetry

/-! At prime inner orders, one repeated mixed sum forces reflection of
the original even cyclic basis along every critical sequence. -/
namespace Green33DifferenceMixing
open Finset Filter Green33Primitive Green33TotientObstruction Green33ThinFactor
open Green33ReflectedLayers Green33SingerBlockingLayers Green33ParitySlides
open scoped Classical Pointwise Topology

/-- Reflection centres separated by the carry give a reflection of the
ordinary unsplit basis, with its original even and odd labels. -/
theorem split_reflection {v:ℕ+} (A C:Finset (ZMod v)) (s:ZMod v)
    (ra:reflected A s) (rc:reflected C (s-1)) : reflected (split A C) (doubleHom v s) := by
  let f:=doubleHom v
  have two:f 1=1+1:=by simpa [f] using (double_coordinates v 0).2.2
  intro x hx
  rcases mem_union.mp hx with even|odd
  · obtain ⟨a,ha,rfl⟩:=mem_image.mp even
    exact mem_union_left _ (mem_image.mpr ⟨s-a,ra _ ha,map_sub f s a⟩)
  obtain ⟨c,hc,rfl⟩:=mem_image.mp odd
  apply mem_union_right _ (mem_image.mpr ⟨s-1-c,rc _ hc,?_⟩)
  change 1+f (s-1-c)=f s-(1+f c)
  rw [map_sub,map_sub,two];abel

/-- The prime and the single-overlap hypotheses are only conditional
at each late index. Other members of the sequence need neither. -/
theorem prime_thin_reflection (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2))) :
    ∀ᶠ i in atTop,(v i).val.Prime → (A i).card*(C i).card=(v i).val+1 →
      ∃ s:ZMod (v i),reflected (A i) s ∧ reflected (C i) (s-1) ∧
        reflected (split (A i) (C i)) (doubleHom (v i) s) := by
  have rate:=budget_rate v A C grow critical
  filter_upwards [all_long_offsets v A C grow full critical 3,
    rate.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i late small
  intro prime size
  have pos:0<(v i:ℝ):=by positivity
  rw [div_lt_iff₀ pos] at small
  have less:2*parityBudget (A i) (C i)<(v i).val:=by
    exact_mod_cast (show 2*(parityBudget (A i) (C i):ℝ)<(v i:ℝ) from by linarith only [small])
  obtain ⟨s,u,ra,rc⟩:=one_overlapped_reflections (A i) (C i) (full_layers _ _ (full i)).1 (by simpa using size)
  have aligned:1+u-s=0:=by
    by_contra non
    let _ : Fact (v i).val.Prime:=⟨prime⟩
    have ord:addOrderOf (1+u-s)=(v i).val:=addOrderOf_eq_prime_iff.mpr ⟨by simp,non⟩
    have big:=late (1+u-s) (by rwa [ord])
    have cap:=reflected_overlap_cost (A i) (C i) s u ra rc (full i) 1 size
    omega
  have eq:u=s-1:=by
    have h:=sub_eq_zero.mp aligned
    rw [←h];abel
  subst u
  exact ⟨s,ra,rc,split_reflection _ _ _ ra rc⟩

#print axioms split_reflection
#print axioms prime_thin_reflection
end Green33DifferenceMixing
