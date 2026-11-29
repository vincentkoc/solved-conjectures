import Green33SparseFactorMirrors
import Green33LayerDifferenceScarcity

/-! Along a critical sequence at even orders, bounded mixed surplus
eventually forces every mixed difference count to match a mixed sum count. -/
namespace Green33SparseReflection
open Finset Filter Green33TranslateOverlap Green33TotientObstruction
open Green33BipartiteEnergy (mixed)
open Green33SingerBlockingLayers Green33ParitySlides Green33ReflectedLayers
open scoped Pointwise Classical Topology

theorem critical_mixed_profiles (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (R:ℕ) : ∀ᶠ i in atTop,∀ e≤R,(A i).card*(C i).card=(v i).val+e →
      ∃ t:ZMod (v i),∀ z,mixed (A i) (-(C i)) (z-t)=mixed (A i) (C i) z := by
  filter_upwards [layers_scarce v A C grow full critical ((R^3).choose 2)] with i small
  intro e he eq
  apply small_surplus_translate _ _ (full_layers _ _ (full i)).1 e (by simpa using eq)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (Nat.pow_le_pow_left he 3))) small.2

theorem difference_full {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A C:Finset G) (full:A+C=univ) (t:G) (eq:∀ z,mixed A (-C) (z-t)=mixed A C z) :
    A-C=univ := by
  apply eq_univ_of_forall;intro x
  obtain ⟨a,ha,c,hc,he⟩:=mem_add.mp (show x+t∈A+C from full ▸ mem_univ _)
  have pos:0 < mixed A C (x+t):=card_pos.mpr ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,he⟩⟩
  rw [←eq,add_sub_cancel_right] at pos
  obtain ⟨⟨b,y⟩,mem⟩:=card_pos.mp pos
  obtain ⟨inP,val⟩:=mem_filter.mp mem
  obtain ⟨hb,hy⟩:=mem_product.mp inP
  obtain ⟨d,hd,rfl⟩:=mem_neg.mp hy
  exact mem_sub.mpr ⟨b,hb,d,hd,by simpa only [sub_eq_add_neg] using val⟩

theorem critical_mixed_differences (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (R:ℕ) : ∀ᶠ i in atTop,(A i).card*(C i).card≤(v i).val+R → A i-C i=univ := by
  filter_upwards [critical_mixed_profiles v A C grow full critical R] with i profiles
  intro cap
  have full':= (full_layers _ _ (full i)).1
  have low:(v i).val≤(A i).card*(C i).card:=by
    have h:=card_add_le (s:=A i) (t:=C i)
    simpa only [full',card_univ,ZMod.card] using h
  let e:=(A i).card*(C i).card-(v i).val
  have eq:(A i).card*(C i).card=(v i).val+e:=by dsimp [e];omega
  obtain ⟨t,h⟩:=profiles e (by omega) eq
  exact difference_full _ _ full' t h

#print axioms critical_mixed_profiles
#print axioms difference_full
#print axioms critical_mixed_differences
end Green33SparseReflection
