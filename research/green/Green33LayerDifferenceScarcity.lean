import Green33TranslateOverlap
import Green33OffsetDivergence

/-! Nonzero translation overlaps inside either actual parity layer
are negligible compared with its size on every critical sequence. -/
namespace Green33SparseReflection
open Finset Filter Green33TranslateOverlap Green33TailEnergy
open Green33SingerBlockingLayers Green33ParitySlides Green33ReflectedLayers
open scoped Classical Pointwise Topology
variable {G H:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem affine_difference_cap (C:Finset H) (D:Finset G) (f:H→+G) (inj:Function.Injective f)
    (s:G) (into:∀ x∈C,s+f x∈D) : maxDifference C ≤ maxDifference D := by
  apply Finset.sup_le;intro t ht
  have ne:f t≠0:=fun zero=>(mem_erase.mp ht).1 (inj (zero.trans (map_zero f).symm))
  apply le_trans _ (Finset.le_sup (f:=fun h=>diffReps D h) (mem_erase.mpr ⟨ne,mem_univ _⟩))
  change ((C×ˢC).filter (fun p:H×H=>p.1-p.2=t)).card≤((D×ˢD).filter (fun p:G×G=>p.1-p.2=f t)).card
  apply card_le_card_of_injOn (fun p:H×H=>(s+f p.1,s+f p.2))
  · intro x hx
    obtain ⟨mem,eq⟩:=mem_filter.mp hx
    obtain ⟨a,b⟩:=mem_product.mp mem
    refine mem_filter.mpr ⟨mem_product.mpr ⟨into _ a,into _ b⟩,?_⟩
    change s+f x.1-(s+f x.2)=f t
    rw [←eq,map_sub];abel
  intro x _ y _ eq
  exact Prod.ext (inj (add_left_cancel (Prod.mk.inj eq).1)) (inj (add_left_cancel (Prod.mk.inj eq).2))

theorem layer_caps {v:ℕ+} (A C:Finset (ZMod v)):
    maxDifference A ≤ maxDifference (split A C) ∧ maxDifference C ≤ maxDifference (split A C) := by
  have inj:=(double_coordinates v 0).1
  refine ⟨affine_difference_cap A _ (doubleHom v) inj 0 ?_,affine_difference_cap C _ (doubleHom v) inj 1 ?_⟩
  · intro a ha;rw [zero_add];exact mem_union_left _ (mem_image_of_mem _ ha)
  intro c hc;exact mem_union_right _ (mem_image_of_mem _ hc)

/-- One late index works for every test bounded by the fixed multiplier. -/
theorem layers_scarce (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (L:ℕ) : ∀ᶠ i in atTop,L*maxDifference (A i)<(A i).card ∧ L*maxDifference (C i)<(C i).card := by
  let q (i:ℕ):ℕ+:=⟨2*(v i).val,by positivity⟩
  let D (i:ℕ):Finset (ZMod (q i)):=split (A i) (C i)
  have big:Tendsto (fun i=>(q i).val) atTop atTop:=tendsto_atTop_mono (fun i=>by change (v i).val≤2*(v i).val;omega) grow
  have van:=green_max_difference q D big critical full
  have rate:Tendsto (fun i=>(L:ℝ)*(maxDifference (D i):ℝ)/Real.sqrt (v i)) atTop (𝓝 0):=by
    have h:=van.const_mul ((L:ℝ)*Real.sqrt 2)
    rw [mul_zero] at h
    convert h using 1
    funext i
    change (L:ℝ)*(maxDifference (D i):ℝ)/Real.sqrt (v i)=(L*Real.sqrt 2)*((maxDifference (D i):ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ))
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp
  obtain ⟨a,c⟩:=balance A C full critical
  filter_upwards [rate.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    a.eventually_const_lt (by norm_num : (1/2:ℝ)<1),c.eventually_const_lt (by norm_num : (1/2:ℝ)<1)] with i small ha hc
  have pos:0<Real.sqrt (v i:ℝ):=by positivity
  rw [div_lt_iff₀ pos] at small
  rw [lt_div_iff₀ pos] at ha hc
  have aa:L*maxDifference (D i)<(A i).card:=by exact_mod_cast small.trans ha
  have cc:L*maxDifference (D i)<(C i).card:=by exact_mod_cast small.trans hc
  obtain ⟨la,lc⟩:=layer_caps (A i) (C i)
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left L la) aa,lt_of_le_of_lt (Nat.mul_le_mul_left L lc) cc⟩

#print axioms affine_difference_cap
#print axioms layer_caps
#print axioms layers_scarce
end Green33SparseReflection
