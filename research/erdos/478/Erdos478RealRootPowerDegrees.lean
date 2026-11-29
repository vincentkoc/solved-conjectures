import Erdos478RealGapIntervals
import Erdos478TranslatedGapPolynomials

/-! Distinct real roots of every sufficiently long translated factorial
gap survive as distinct signed powers. -/
namespace Erdos478.MultiplicativeErasures
open Polynomial Finset LocalSpacing
noncomputable section

theorem translated_real_root_embedding (r k : ℕ) (large : 6≤k) :
    ∃ e : Fin k ↪ ℝ,∀ i,(translatedGap ℝ r k).IsRoot (e i) := by
  have root (i : Fin k) := root_in_half_grid_interval large i.isLt
  choose x between zero using root
  have strict : StrictMono x := by
    intro i j lt
    have le : halfGrid (i.val+1)≤halfGrid j.val := by
      unfold halfGrid
      exact sub_le_sub_right (by exact_mod_cast (show i.val+1≤j.val from lt)) _
    exact (between i).2.trans ((le.trans_lt (between j).1))
  let f (i : Fin k) := x i-(r:ℝ)
  have inj : Function.Injective f := fun i j same => strict.injective (sub_left_inj.mp same)
  refine ⟨⟨f,inj⟩,?_⟩
  intro i
  change ((descPochhammer ℝ k-1).taylor (r:ℝ)).eval (x i-r)=0
  rw [taylor_eval,sub_add_cancel]
  exact zero i

theorem signed_power_injective {m : ℕ} (pos : 0<m) :
    Function.Injective (fun x : ℝ => (x^m,decide (0≤x))) := by
  intro x y eq
  have power : x^m=y^m := congrArg Prod.fst eq
  have sign : decide (0≤x)=decide (0≤y) := congrArg Prod.snd eq
  have ax : |x|^m=|y|^m := by rw [←abs_pow,←abs_pow,power]
  have same := (pow_left_inj₀ (abs_nonneg x) (abs_nonneg y) pos.ne').mp ax
  by_cases hx : 0≤x
  · have hy : 0≤y := by simpa [hx] using sign.symm
    simpa only [abs_of_nonneg hx,abs_of_nonneg hy] using same
  · have hy : ¬0≤y := by simpa [hx] using sign.symm
    simpa only [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy),neg_inj] using same

theorem degree_from_real_powers {k m : ℕ} (e : Fin k ↪ ℝ) (exponent : 0<m)
    (f : ℝ[X]) (nonzero : f≠0) (roots : ∀ i,f.IsRoot ((e i)^m)) : k≤2*f.natDegree := by
  classical
  let encode (i : Fin k) : (↥f.roots.toFinset) × Bool :=
    (⟨(e i)^m,Multiset.mem_toFinset.mpr ((mem_roots nonzero).mpr (roots i))⟩,decide (0≤e i))
  have inj : Function.Injective encode := by
    intro i j same
    apply e.injective
    apply signed_power_injective exponent
    have hs : (encode i).2=(encode j).2 := congrArg Prod.snd same
    exact Prod.ext (congrArg (fun z => z.1.val) same) hs
  have count := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at count
  have bound := f.roots.toFinset_card_le.trans f.card_roots'
  omega

#print axioms translated_real_root_embedding
#print axioms signed_power_injective
#print axioms degree_from_real_powers
end
end Erdos478.MultiplicativeErasures
