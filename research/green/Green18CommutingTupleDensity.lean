import Green18CentralizerAverages
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! # The density of ordered commuting tuples -/

namespace Green18CommutingTupleDensity

open Finset Fintype Green18CentralizerAverages

abbrev Tuple (G : Type*) [Group G] (r : ℕ) :=
  {x : Fin r → G // ∀ i j, Commute (x i) (x j)}

noncomputable def weight (G : Type*) [Group G] [Fintype G] (r : ℕ) : ℝ :=
  (Nat.card (Tuple G r) : ℝ) / (card G : ℝ)^r

noncomputable def split (G : Type*) [Group G] (r : ℕ) :
    Tuple G (r+1) ≃ Σ g : G, Tuple (Subgroup.centralizer ({g} : Set G)) r where
  toFun x := ⟨x.1 0, ⟨fun i => ⟨x.1 i.succ, Subgroup.mem_centralizer_singleton_iff.mpr (x.2 _ _)⟩,
    fun i j => Subtype.ext (x.2 _ _)⟩⟩
  invFun x := ⟨Fin.cons x.1 (fun i => (x.2.1 i : G)), by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact Commute.refl _
    · simpa [Commute,SemiconjBy] using (Subgroup.mem_centralizer_singleton_iff.mp (x.2.1 _).2).symm
    · simpa [Commute,SemiconjBy] using Subgroup.mem_centralizer_singleton_iff.mp (x.2.1 _).2
    · exact congrArg Subtype.val (x.2.2 _ _)⟩
  left_inv x := by apply Subtype.ext; funext i; cases i using Fin.cases <;> rfl
  right_inv := by rintro ⟨g,x⟩; rfl

theorem mean_pow {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (r : ℕ) :
    (mean f)^r ≤ mean (fun x => (f x)^r) := by
  let w (_ : X) : ℝ := (card X : ℝ)⁻¹
  have norm : ∑ x, w x = 1 := by simp [w,Fintype.card_ne_zero]
  have h := (convexOn_pow (𝕜 := ℝ) r).map_sum_le (t := univ) (fun x _ => show 0 ≤ w x by positivity)
    norm (fun x _ => show f x ∈ Set.Ici 0 from hf x)
  simpa only [smul_eq_mul,w,← mul_sum,mean,div_eq_inv_mul] using h

theorem density_nonneg {G : Type*} [Group G] [Fintype G] (g : G) :
    0 ≤ density (Subgroup.centralizer ({g} : Set G)) := by unfold density; positivity

theorem density_mean {G : Type*} [Group G] [Fintype G] :
    mean (fun g : G => density (Subgroup.centralizer ({g} : Set G))) = (commProb G : ℝ) := by
  have hyp (g : G) : mean (fun x : G => indicator x g) = density (Subgroup.centralizer ({g} : Set G)) := by
    simpa only [MonoidHom.id_apply, Subgroup.comap_id] using sampled (MonoidHom.id G) g
  simp_rw [← hyp]
  exact (mean_swap indicator).symm.trans identity

theorem recursion (G : Type*) [Group G] [Fintype G] (r : ℕ) :
    weight G (r+1) = mean (fun g : G =>
      let C := Subgroup.centralizer ({g} : Set G)
      density C ^r * (Nat.card (Tuple C r) : ℝ) / (Nat.card C : ℝ)^r) := by
  classical
  have eq : Nat.card (Tuple G (r+1)) = ∑ g : G, Nat.card (Tuple (Subgroup.centralizer ({g} : Set G)) r) := by
    rw [Nat.card_congr (split G r),Nat.card_sigma]
  simp only [weight,mean,eq,Nat.cast_sum,pow_succ]
  rw [div_mul_eq_div_div]
  congr 1
  rw [sum_div]
  apply Finset.sum_congr rfl
  intro g _
  have h : (Nat.card (Subgroup.centralizer ({g} : Set G)) : ℝ) ≠ 0 := by exact_mod_cast Finite.card_pos.ne'
  unfold density
  rw [div_pow]
  field_simp

theorem lower (r : ℕ) (G : Type*) [Group G] [Fintype G] :
    (commProb G : ℝ)^(r.choose 2) ≤ weight G r := by
  classical
  induction r generalizing G with
  | zero =>
    have : Unique (Tuple G 0) := ⟨⟨⟨fun i => i.elim0,fun i => i.elim0⟩⟩,fun x => Subtype.ext (Subsingleton.elim ..)⟩
    simp [weight]
  | succ r ih =>
    have cp : 0 ≤ (commProb G : ℝ) := by exact_mod_cast (commProb_pos (M := G)).le
    rw [recursion,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]
    calc
      _ ≤ mean (fun g : G => density (Subgroup.centralizer ({g} : Set G)) ^r) * (commProb G : ℝ)^(r.choose 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← density_mean]
        exact mean_pow _ density_nonneg r
      _ = mean (fun g : G => density (Subgroup.centralizer ({g} : Set G)) ^r * (commProb G : ℝ)^(r.choose 2)) := by
        simp only [mean, ← sum_mul,div_mul_eq_mul_div]
      _ ≤ _ := by
        apply mean_mono
        intro g
        let C := Subgroup.centralizer ({g} : Set G)
        have lhs := (pow_le_pow_left₀ cp (subgroup C) (r.choose 2)).trans (ih C)
        have h := mul_le_mul_of_nonneg_left lhs (pow_nonneg (density_nonneg g) r)
        simpa only [C,weight,Nat.card_eq_fintype_card,mul_div_assoc] using h

end Green18CommutingTupleDensity

#print axioms Green18CommutingTupleDensity.split
#print axioms Green18CommutingTupleDensity.lower
