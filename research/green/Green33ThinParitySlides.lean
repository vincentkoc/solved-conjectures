import Green33PrimeThinReflection

/-! At prime inner orders, a critical one-overlapped basis has
no full nontrivial parity slide. The intermediate finite obstruction
applies to any two reflected factors with the stated mixed surplus. -/
namespace Green33DifferenceMixing
open Finset Filter Green33Primitive Green33ThinFactor Green33TotientObstruction
open Green33ReflectedLayers Green33SingerBlockingLayers Green33ParitySlides Green33TailEnergy
open scoped Classical Pointwise Topology

theorem prime_alignment {v:ℕ+} (prime:v.val.Prime) (A C:Finset (ZMod v)) (s u:ZMod v)
    (ra:reflected A s) (rc:reflected C u) (full:split A C+split A C=univ)
    (e B:ℕ) (excess:A.card*C.card=v.val+e)
    (budget:(A.card+C.card)^2+2*(A.card+C.card)≤4*v.val+B)
    (separation:(A+A).card*(A.card^2+B)+2*v.val*B*(1+e*(e+1))<v.val*(A.card^2+B)) :
    1+u=s := by
  let t:=1+u-s
  by_contra ne
  have non:t≠0:=sub_ne_zero.mpr ne
  let _ : Fact v.val.Prime:=⟨prime⟩
  have ord:addOrderOf t=v.val:=addOrderOf_eq_prime_iff.mpr ⟨by simp,non⟩
  have apos:0<A.card:=by
    by_contra! low
    rw [Nat.le_zero.mp low,zero_mul] at excess;have p:=v.pos;omega
  have test:B*v.val<(A.card^2+B)*addOrderOf t:=by rw [ord,Nat.add_mul];nlinarith only [Nat.mul_pos (pow_pos apos 2) v.pos]
  have point:=parity_offset_tradeoff A C full B budget t test
  change v.val*(A.card^2+B)≤(A+A).card*(A.card^2+B)+2*v.val*B*offsetCount A C t at point
  have loss:=reflected_overlap_cost A C s u ra rc full e excess
  change offsetCount A C t≤_ at loss
  exact (not_le_of_gt separation) (point.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ loss) _))

private theorem mirror_slide {G:Type} [AddCommGroup G] [DecidableEq G]
    (C:Finset G) (h u:G) (rc:reflected C u) : reflected ({h}+C) (u+(h+h)) := by
  intro x hx
  obtain ⟨a,ha,c,hc,rfl⟩:=mem_add.mp hx
  rw [mem_singleton.mp ha]
  exact mem_add.mpr ⟨h,mem_singleton_self _,u-c,rc _ hc,by abel⟩

/-- The sufficient finite inequality depends only on the original
sizes and even self-sum set, hence survives every proposed slide. -/
theorem reflected_slide_axes {v:ℕ+} (prime:v.val.Prime) (A C:Finset (ZMod v)) (s u:ZMod v)
    (ra:reflected A s) (rc:reflected C u) (full:split A C+split A C=univ)
    (e B:ℕ) (excess:A.card*C.card=v.val+e)
    (budget:(A.card+C.card)^2+2*(A.card+C.card)≤4*v.val+B)
    (separation:(A+A).card*(A.card^2+B)+2*v.val*B*(1+e*(e+1))<v.val*(A.card^2+B)) (h:ZMod v) :
    slide A C h+slide A C h=univ ↔ h+h=0 := by
  constructor
  · intro good
    have base:=prime_alignment prime A C s u ra rc full e B excess budget separation
    have after:=prime_alignment prime A ({h}+C) s (u+(h+h)) ra (mirror_slide C h u rc) good e B
      (by rwa [card_singleton_add]) (by rwa [card_singleton_add]) separation
    rw [←add_assoc,base] at after
    exact add_left_cancel (show s+(h+h)=s+0 by simpa only [add_zero] using after)
  intro fix
  have lower:=(slide_card A C h full).1
  rw [fix,show diffReps (A+A) 0=(A+A).card by simp only [diffReps,sub_eq_zero,←diag_eq_filter,diag_card]] at lower
  apply eq_univ_of_card
  apply le_antisymm (card_le_univ _)
  rw [ZMod.card];omega

private theorem separated (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (e:ℕ→ℕ)
    (saving:Tendsto (fun i=>(parityBudget (A i) (C i):ℝ)*(1+(e i:ℝ)*(e i+1))/(v i:ℝ)) atTop (𝓝 0)):
    ∀ᶠ i in atTop,let a:=(A i).card;let B:=parityBudget (A i) (C i)
      (A i+A i).card*(a^2+B)+2*(v i).val*B*(1+e i*(e i+1))<(v i).val*(a^2+B) := by
  let n (i:ℕ):ℝ:=v i
  let a (i:ℕ):ℝ:=(A i).card
  let u (i:ℕ):ℝ:=(A i+A i).card
  let b (i:ℕ):ℝ:=parityBudget (A i) (C i)
  have pos (i:ℕ):0<n i:=by dsimp [n];positivity
  have mass:Tendsto (fun i=>a i^2/n i) atTop (𝓝 1):=by
    have h:Tendsto (fun i=>a i/Real.sqrt (n i)) atTop (𝓝 1):=(balance A C full critical).1
    have eq (i:ℕ):Real.sqrt (n i)^2=n i:=Real.sq_sqrt (pos i).le
    simpa only [div_pow,eq,one_pow] using h.pow 2
  have support:Tendsto (fun i=>u i/n i) atTop (𝓝 (1/2)):= (critical_support A C grow full critical).1
  filter_upwards [mass.eventually_const_lt (by norm_num : (1/2:ℝ)<1),
    support.eventually_lt_const (by norm_num : (1/2:ℝ)<3/4),saving.eventually_lt_const (by norm_num : (0:ℝ)<1/16)] with i ha hu he
  rw [lt_div_iff₀ (pos i)] at ha
  rw [div_lt_iff₀ (pos i)] at hu he
  let E:ℝ:=1+(e i:ℝ)*(e i+1)
  change b i*E<_ at he
  have num:=mul_lt_mul_of_pos_left he (pos i)
  have low:=mul_lt_mul_of_pos_left ha (show 0<n i-u i by linarith only [hu,pos i])
  have high:=mul_lt_mul_of_pos_right hu (pos i)
  have comp:=mul_nonneg (show 0≤n i-u i by linarith only [hu,pos i]) (show 0≤b i by dsimp [b];positivity)
  have out:u i*(a i^2+b i)+2*n i*b i*E<n i*(a i^2+b i):=by nlinarith only [num,low,high,comp]
  dsimp only [u,a,n,b,E] at out
  exact_mod_cast out

/-- The near-critical criterion for any reflected pair of layers.
One repeated mixed sum supplies both reflections by Shinohara's theorem. -/
theorem critical_reflected_axes (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (e:ℕ→ℕ)
    (saving:Tendsto (fun i=>(parityBudget (A i) (C i):ℝ)*(1+(e i:ℝ)*(e i+1))/(v i:ℝ)) atTop (𝓝 0)):
    ∀ᶠ i in atTop,(v i).val.Prime → (A i).card*(C i).card=(v i).val+e i →
      ∀ s u,reflected (A i) s → reflected (C i) u → ∀ h,
        slide (A i) (C i) h+slide (A i) (C i) h=univ ↔ h+h=0 := by
  filter_upwards [separated v A C grow full critical e saving] with i hi
  intro prime excess s u ra rc h
  have fit:=fits (2*(v i).val) ((A i).card+(C i).card)
  apply reflected_slide_axes prime (A i) (C i) s u ra rc (full i) (e i) (parityBudget (A i) (C i)) excess _ hi h
  dsimp only [parityBudget];omega

theorem prime_one_overlap_axes (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2))) :
    ∀ᶠ i in atTop,(v i).val.Prime → (A i).card*(C i).card=(v i).val+1 → ∀ h,
      slide (A i) (C i) h+slide (A i) (C i) h=univ ↔ h+h=0 := by
  have saving:= (budget_rate v A C grow critical).mul_const 3
  have normalized:Tendsto (fun i=>(parityBudget (A i) (C i):ℝ)*(1+(1:ℝ)*(1+1))/(v i:ℝ)) atTop (𝓝 0):=by
    norm_num only [one_add_one_eq_two,one_mul] at *
    simpa only [show (1:ℝ)+2=3 by norm_num,div_mul_eq_mul_div,zero_mul] using saving
  filter_upwards [critical_reflected_axes v A C grow full critical (fun _=>1) (by simpa only [Nat.cast_one] using normalized)] with i hi
  intro prime size
  obtain ⟨s,u,ra,rc⟩:=one_overlapped_reflections (A i) (C i) (full_layers _ _ (full i)).1 (by simpa using size)
  exact hi prime size s u ra rc

#print axioms prime_alignment
#print axioms reflected_slide_axes
#print axioms critical_reflected_axes
#print axioms prime_one_overlap_axes
end Green33DifferenceMixing
