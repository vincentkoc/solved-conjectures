import Green53HeavyRowEnergy
import Green53HeavyLightCharacters
import Green53LowIncidenceOrientation
import Green53SparseFrameAsymptotics

/-! # Completing the light layers while preserving the initial central event -/

open scoped Pointwise

namespace Green53HeavyBasisWindows
open Finset Green53SparseFrameReadings
open Green53AlignedBallPatterns (outside damaged_starts)
open scoped Classical Pointwise
variable {I P J : Type*} [Fintype I] [Fintype P] [Fintype J]

theorem signed_load (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F) (p : P → J → F)
    (H : Finset J) (v : residualRows (frameSupport b) H → J) (D : ℕ)
    (load : ∀ j,(fiber v j).card≤D) (r : Fin (Fintype.card (I×P))) (j : J) :
    ∑ e∈fiber v j,|frameWeight b c p r e.val| ≤ (D:ℤ) := by
  classical
  calc
    _ ≤ ∑ _e∈fiber v j,(1:ℤ) := by
      apply sum_le_sum
      intro e _
      have one (y : F) : |Green51Hadamard.sign y|=1 := by
        by_cases h:y=0 <;> simp [Green51Hadamard.sign,h]
      by_cases h:e.val.1=((Fintype.equivFin (I×P)).symm r).1 <;> simp [frameWeight,h,abs_mul,one]
    _ = ((fiber v j).card:ℤ) := by simp
    _ ≤ _ := by exact_mod_cast load j

theorem conditional_patterns (b : I → (J → F) ≃ₗ[F] (J → F)) (B D A T : ℕ) (ap : 0<A) (tp : 0<T)
    (width : ∀ e,(frameSupport b e).card≤B)
    (energy : 2*Fintype.card (I×P)*(heavy (frameSupport b) D).card ≤ T^2)
    (c : I → J → F) (p : P → J → F) (Z : Finset (J → F)) (R : ℕ)
    (room : 2*R+T+(D*B+2)*scaled_bound (Fintype.card (I×P)) D (Fintype.card J) A < Fintype.card J) :
    2^Fintype.card J ≤ 2*scaled_cost (Fintype.card (I×P)) D A^(D*B+1)*
      ((univ.filter (fun x : J → F => ∀ u,x+p u∈outside b c R \ Z)).card+Fintype.card P*Z.card) := by
  classical
  let m := Fintype.card (I×P)
  let S := frameSupport b
  let H := heavy S D
  let V := residualRows S H
  let S' (e:V) := S e.val
  let w (r:Fin m) (e:V) := frameWeight b c p r e.val
  obtain ⟨col,v,small,frozen,pivpos,ord,load⟩ := separate_orientation S B D width
  let a := coeff S' v w
  let cap := scaled_bound m D (Fintype.card J) A
  let C := scaled_cost m D A
  let L := D*B+1
  let G := heavySlab b c p H T
  let X := G ∩ prefixWords col a cap (L+1)
  have causal : earlier col a := coeff_earlier S' v col ord w
  have frac : layer_fraction col a cap C :=
    scaled_fraction col a D A ap (coeff_bounded S' v w D (signed_load b c p H v D load))
  have kept : G.card ≤ C^L*X.card := by
    apply anchored_count col a cap C causal frac G (fun x _ => zero_prefix S' v col w pivpos cap x)
    intro k kp x hx u
    refine mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
    rw [heavy_stable b c p H z _ x (initial_stable col H frozen k kp x u)]
    exact (mem_filter.mp hx).2 z
  have final : X.card ≤ (univ.filter (fun x : J → F => ∀ u,x+p u∈outside b c R \ Z)).card+Fintype.card P*Z.card := by
    apply (damaged_starts X p Z).trans
    apply Nat.add_le_add_right
    apply card_le_card
    intro x hx
    obtain ⟨ok,avoid⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _,fun u => mem_sdiff.mpr ⟨?_,avoid u⟩⟩
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    let r := Fintype.equivFin (I×P) (i,u)
    have hs := (abs_le.mp ((mem_filter.mp (mem_inter.mp ok).1).2 (i,u))).2
    have ls : (reading S' w x r:ℝ) ≤ ((L+1:ℕ):ℝ)*cap := by
      rw [←sum_layers S' v col ord w (L+1) small x r]
      calc
        _ ≤ ∑ _k∈range (L+1),(cap:ℝ) := sum_le_sum fun k hk => (abs_le.mp ((mem_filter.mp (mem_inter.mp ok).2).2 k (mem_range.mp hk) r)).2
        _ = _ := by simp
    have eq := residual_identity b c p H i u x
    change (Fintype.card J:ℝ)-2*(hammingDist (b i (x+p u)) (c i):ℝ) = heavyScore b c p H (i,u) x+(reading S' w x r:ℝ) at eq
    have free : 2*(R:ℝ)+T+((L+1:ℕ):ℝ)*cap<(Fintype.card J:ℝ) := by exact_mod_cast room
    have far : (R:ℝ)<(hammingDist (b i (x+p u)) (c i):ℝ) := by linarith only [hs,ls,eq,free]
    exact_mod_cast far
  have half := heavy_half b c p H T tp energy
  exact half.trans ((Nat.mul_le_mul_left 2 (kept.trans (Nat.mul_le_mul_left _ final))).trans_eq (by ring))
end Green53HeavyBasisWindows

#print axioms Green53HeavyBasisWindows.signed_load
#print axioms Green53HeavyBasisWindows.conditional_patterns
