import Green33OffsetDivergence
import Green33CommonDifferenceSurplus
import Green33ReflectedDifferenceTargets

/-! Two reflected layers with few excess mixed pairs cannot choose
reflection centres whose offsets have large order at critical size. -/
namespace Green33DifferenceMixing
open Finset Filter Green33Primitive Green33TotientObstruction Green33ParitySlides Green33SingerBlockingLayers
open scoped Classical Pointwise Topology

private theorem reflected_sum {G:Type} [AddCommGroup G] [DecidableEq G] (S:Finset G) (s:G)
    (mirror:reflected S s):S+S=s +ᵥ (S-S) := by
  ext x;constructor
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hx
    exact mem_vadd_finset.mpr ⟨a-(s-b),sub_mem_sub ha (mirror _ hb),by change s+(a-(s-b))=a+b;abel⟩
  intro hx
  obtain ⟨z,hz,rfl⟩:=mem_vadd_finset.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hz
  exact mem_add.mpr ⟨a,ha,s-b,mirror _ hb,by change a+(s-b)=s+(a-b);abel⟩

theorem reflected_overlap_cost {v:ℕ+} (A C:Finset (ZMod v)) (s u:ZMod v)
    (ra:reflected A s) (rc:reflected C u) (full:split A C+split A C=univ)
    (e:ℕ) (excess:A.card*C.card=v.val+e):
    offsetCount A C (1+u-s)≤1+e*(e+1) := by
  have same:offsetCount A C (1+u-s)=((A-A)∩(C-C)).card:=by
    dsimp only [offsetCount]
    rw [reflected_sum A s ra,reflected_sum C u rc,←add_vadd,←add_vadd,
      sub_add_cancel,←vadd_finset_inter,card_vadd_finset]
  rw [same]
  apply common_differences A C (full_layers A C full).1 e
  rwa [ZMod.card]

/-- Every late reflected pair with this mixed surplus has its centre
offset of order at most twice the Fourier budget. The tested centres
can vary with the modulus. -/
theorem centres_low_order (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (e:ℕ→ℕ) (excess:∀ i,(A i).card*(C i).card=(v i).val+e i)
    (saving:Tendsto (fun i=>(parityBudget (A i) (C i):ℝ)*(1+(e i:ℝ)*(e i+1))/(v i:ℝ)) atTop (𝓝 0)):
    ∀ᶠ i in atTop,∀ s u:ZMod (v i),reflected (A i) s → reflected (C i) u →
      (A i).card^2*addOrderOf (1+u-s)+parityBudget (A i) (C i)*addOrderOf (1+u-s)≤parityBudget (A i) (C i)*(v i).val := by
  have law:=critical_offset_tradeoff v A C grow full critical (1/8) (by norm_num)
  filter_upwards [law,saving.eventually_lt_const (by norm_num : (0:ℝ)<1/8)] with i gap small
  intro s u ra rc
  rw [←Nat.add_mul]
  by_contra! long
  have low:=gap (1+u-s) long
  have cap:=reflected_overlap_cost (A i) (C i) s u ra rc (full i) (e i) (excess i)
  have rcost:(offsetCount (A i) (C i) (1+u-s):ℝ)≤1+(e i:ℝ)*(e i+1):=by exact_mod_cast cap
  have mono:=mul_le_mul_of_nonneg_left rcost (show 0≤(parityBudget (A i) (C i):ℝ) by positivity)
  rw [div_lt_iff₀ (by positivity : 0<(v i:ℝ))] at small
  exact (not_le_of_gt (small.trans low)) mono

#print axioms reflected_overlap_cost
#print axioms centres_low_order
end Green33DifferenceMixing
