import Erdos478CoprimeRootMoments
import Green60CircleLargerSieve

/-! # Harmonic prime mass of the projected-circle capacities -/

namespace Green60ProjectedPrimeMass

open Finset Polynomial Filter Real Set Green60CircleLargerSieve
open Arxiv.«2211.10788».HosoyaLargerSieve Erdos478.RootMoments
open scoped Topology

noncomputable def gaussian : ℤ[X] := X^2+1

theorem first : Tendsto (fun Q => mean Q (Erdos478.RootMoments.roots gaussian)) atTop (𝓝 1) := by
  apply first_mean mertensAverage gaussian
  · unfold gaussian
    monicity!
  · simp only [gaussian,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have h : (X^2+1 : ℚ[X]).natDegree=2 := by compute_degree!
      simp [h]
    · intro x h
      simp [Polynomial.IsRoot.def] at h
      nlinarith [sq_nonneg x]

theorem split_two {p : ℕ} (pr : p.Prime) (big : 2<p) (split : p%4≠3) :
    2≤Erdos478.RootMoments.roots gaussian p := by
  classical
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨z,hz⟩ : IsSquare (-1 : ZMod p) := by
    simpa [FiniteField.isSquare_neg_one_iff,ZMod.card] using split
  have unit : z≠0 := by rintro rfl; simp at hz
  have two : (2 : ZMod p)≠0 := by
    intro e
    exact (Nat.not_dvd_of_pos_of_lt (by norm_num) big) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e))
  have distinct : z≠ -z := by
    intro eq
    have e : (2:ZMod p)*z=0 := by linear_combination eq
    exact (mul_ne_zero two unit) e
  have hit (x : ZMod p) (e : x*x=z*z) : gaussian.eval₂ (Int.castRingHom _) x=0 := by
    simp [gaussian,sq,e,←hz]
  let f : Bool → Erdos478.RootPairs.solutions gaussian (ZMod p) :=
    fun b => if b then ⟨z,hit z rfl⟩ else ⟨-z,hit (-z) (by ring)⟩
  have inj : Function.Injective f := by
    intro x y eq
    have v := congrArg Subtype.val eq
    cases x <;> cases y <;> simp_all [f,Ne.symm distinct]
  have n := Nat.card_le_card_of_injective f inj
  change (2 : ℝ) ≤ Nat.card (Erdos478.RootPairs.solutions gaussian (ZMod p))
  exact_mod_cast (by simpa using n : 2 ≤ Nat.card (Erdos478.RootPairs.solutions gaussian (ZMod p)))

theorem weight_mean (δ : ℝ) :
    Tendsto (fun Q => mean Q (fun p => 2-δ-Erdos478.RootMoments.roots gaussian p/2)) atTop (𝓝 (3/2-δ)) := by
  have one := constant_mean mertensAverage
  change Tendsto (fun Q => mean Q (1 : ℕ→ℝ)) atTop (𝓝 1) at one
  have lim := (one.const_mul (2-δ)).sub (first.const_mul (1/2))
  have eq : (fun p => 2-δ-Erdos478.RootMoments.roots gaussian p/2)=
      (2-δ) • (1 : ℕ→ℝ) - (1/2 : ℝ) • Erdos478.RootMoments.roots gaussian := by ext p; simp; ring
  rw [eq]
  simpa [map_sub,map_smul,smul_eq_mul] using (by convert lim using 1 <;> first | rfl | ring :
    Tendsto (fun Q => (2-δ)*mean Q (1 : ℕ→ℝ)-(1/2)*mean Q (Erdos478.RootMoments.roots gaussian)) atTop (𝓝 (3/2-δ)))

theorem mass_lower {α : ℝ} (alpha : α<3/2) :
    ∀ᶠ Q : ℕ in atTop, α≤testMass cap Q/log Q := by
  let δ := (3/2-α)/2
  have dp : 0<δ := by dsimp [δ]; linarith
  obtain ⟨B,big⟩ := exists_nat_gt (max 3 (6/δ))
  let f := fun p => 2-δ-Erdos478.RootMoments.roots gaussian p/2
  let w := fun p => if B<p then f p else 0
  have lim : Tendsto (fun Q => mean Q w) atTop (𝓝 (3/2-δ)) := by
    have ch := negligible (a := w) (b := f) B (fun p h _ => if_pos h)
    have wf : Tendsto (fun Q => mean Q f) atTop (𝓝 (3/2-δ)) := weight_mean δ
    simpa only [sub_add_cancel,zero_add] using ch.add wf
  have thresh : α<3/2-δ := by dsimp [δ]; linarith
  filter_upwards [lim.eventually_const_lt thresh] with Q hQ
  apply hQ.le.trans
  apply div_le_div_of_nonneg_right _ (log_natCast_nonneg _)
  apply sum_le_sum
  intro p hp
  have pr := Nat.prime_of_mem_primesLE hp
  have pp : 0<(p:ℝ) := by exact_mod_cast pr.pos
  have cp : 0<(cap p:ℝ) := by exact_mod_cast cap_pos pr
  have bound : w p*(cap p)≤(p:ℝ) := by
    by_cases good : B<p
    · have g : max 3 (6/δ)<(p:ℝ) := big.trans (by exact_mod_cast good)
      have b1 : 2<p := by exact_mod_cast (show (2:ℝ)<p by linarith [le_max_left (3:ℝ) (6/δ)])
      have b2 := (div_lt_iff₀ dp).mp ((le_max_right (3:ℝ) (6/δ)).trans_lt g)
      dsimp [w,f]; rw [if_pos good]
      by_cases inert : p%4=3
      · have cap2 : 2*cap p≤p+3 := by simp only [cap,if_pos inert]; omega
        have le : (2:ℝ)*cap p≤p+3 := by exact_mod_cast cap2
        have non : 0≤Erdos478.RootMoments.roots gaussian p := by unfold Erdos478.RootMoments.roots; positivity
        by_cases low : 2-δ≤0
        · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) cp.le).trans pp.le
        · nlinarith [mul_nonneg non cp.le, mul_nonneg (show 0≤2-δ by linarith)
            (show 0≤(p:ℝ)+3-2*cap p by linarith)]
      · have z := split_two pr b1 inert
        simp only [cap,if_neg inert]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 2-δ-Erdos478.RootMoments.roots gaussian p/2-1≤0 by linarith) pp.le]
    · simp [w,good,pp.le]
  have ratio := (div_le_div_iff₀ pp cp).mpr (show w p*(cap p)≤1*p by simpa using bound)
  calc
    w p*log p/p = (w p/p)*log p := by ring
    _ ≤ (1/(cap p:ℝ))*log p := mul_le_mul_of_nonneg_right ratio (log_natCast_nonneg _)
    _ = _ := by ring

end Green60ProjectedPrimeMass

#print axioms Green60ProjectedPrimeMass.mass_lower
