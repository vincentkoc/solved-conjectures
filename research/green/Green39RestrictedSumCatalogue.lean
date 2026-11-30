import Green39RestrictedSumVolumes
import Green39TripleCatalogue
import Green39SmallSumsetCoverTail

/-! # A finite family of templates containing all covers with a small mixed sumset -/

open Finset Green39RestrictedSumGenerators Green39RestrictedSumVolumes Green39TripleCatalogue
open Green39SmallSumsetCoverTail Green39CatalogueTails Green39IndependentSliceProbability Green39TypicalDifferenceSet
open scoped Pointwise Classical

namespace Green39RestrictedSumCatalogue

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def templates (r v m : ℕ) : Finset (Finset G) :=
  ((small (G:=G) v).image fun X => sums r X - sums (r-1) X).filter fun B => B.card ≤ m

theorem size (r v m : ℕ) :
    (templates (G:=G) r v m).card ≤ (v+1)*(Fintype.card G)^v :=
  (card_filter_le ..).trans (card_image_le.trans (small_count v Fintype.card_pos))

theorem capture {h r v : ℕ} {K L : ℝ} (hp : 0<h) (rp : 0<r) (kp : 0≤K)
    (code : K^r*h < ((v+1).choose r : ℝ)) (vol : K^(2*r-1)*h ≤ L)
    {A : Finset G} (bad : smallMixedCover h ⌊K*h⌋₊ A) :
    ∃ B ∈ templates r v ⌊L⌋₊, A+B=univ := by
  classical
  obtain ⟨T,S,covers,hfit,sumcap⟩ := bad
  obtain ⟨U,usub,uc⟩ := exists_subset_card_eq hfit
  have origin : (0:G)∈A+T := by rw [covers];exact mem_univ _
  obtain ⟨_,_,t,ht,_⟩ := Finset.mem_add.mp origin
  let T' := T+{-t}
  have zero : 0∈T' := Finset.mem_add.mpr ⟨t,ht,-t,mem_singleton_self _,by simp⟩
  have whole : A+T'=univ := by
    apply eq_univ_of_forall
    intro z
    have there : z+t ∈ A+T := by rw [covers];exact mem_univ _
    obtain ⟨a,ha,y,hy,eq⟩ := Finset.mem_add.mp there
    exact Finset.mem_add.mpr ⟨a,ha,y+(-t),Finset.mem_add.mpr ⟨y,hy,-t,mem_singleton_self _,rfl⟩,by rw [←add_assoc,eq];abel⟩
  have Npos : 0<(U.card:ℝ) := by rw [uc];exact_mod_cast hp
  have kbound : (U+T').card/(U.card:ℝ) ≤ K := by
    apply (div_le_iff₀ Npos).mpr
    have inclusion : U+T⊆S+T := Finset.add_subset_add_right usub
    have bound := (card_le_card inclusion).trans (show (S+T).card≤⌊K*h⌋₊ by rwa [add_comm])
    dsimp only [T']
    rw [←add_assoc,card_add_singleton,uc]
    exact (show ((U+T).card:ℝ)≤⌊K*h⌋₊ by exact_mod_cast bound).trans (Nat.floor_le (by positivity))
  obtain ⟨X,_,inside,choose,sz⟩ := volume T' U zero (card_pos.mp (uc ▸ hp)) rp
  have compare (j : ℕ) : ((U+T').card/(U.card:ℝ))^j*U.card ≤ K^j*h := by
    calc
      _ ≤ K^j*U.card := by gcongr
      _ = _ := by rw [uc]
  have len : X.card≤v := by
    by_contra! too_many
    have lower := Nat.choose_le_choose r (show v+1 ≤ X.card by omega)
    exact (not_lt_of_ge (show ((v+1).choose r:ℝ)≤X.card.choose r by exact_mod_cast lower))
      ((choose.trans (compare r)).trans_lt code)
  refine ⟨sums r X-sums (r-1) X,mem_filter.mpr ⟨mem_image.mpr ⟨X,(Green39TripleCatalogue.small_iff ..).mpr len,rfl⟩,
    Nat.le_floor ((sz.trans (compare _)).trans vol)⟩,?_⟩
  apply univ_subset_iff.mp
  rw [←whole]
  exact Finset.add_subset_add_left inside

theorem probability {k h r v : ℕ} {K L E : ℝ} (hp : 0<h) (rp : 0<r) (kp : 0≤K) (ep : 0≤E)
    (code : K^r*h < ((v+1).choose r : ℝ)) (vol : K^(2*r-1)*h ≤ L)
    (fixed : ∀ B : Finset G, B.card ≤ ⌊L⌋₊ → chance (fun A => A+B=univ) k ≤ E) :
    chance (smallMixedCover (G:=G) h ⌊K*h⌋₊) k ≤ (((v+1)*(Fintype.card G)^v:ℕ):ℝ)*E := by
  let I := templates (G:=G) r v ⌊L⌋₊
  have sub := chance_mono k (Q:=fun A => ∃ B∈I, A+B=univ) (fun _ bad => capture hp rp kp code vol bad)
  apply sub.trans ((chance_catalogue I _ k).trans ?_)
  calc
    _ ≤ ∑ _B∈I, E := sum_le_sum fun B hb => fixed B (mem_filter.mp hb).2
    _ = I.card*E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size (G:=G) r v ⌊L⌋₊) ep

#print axioms capture
#print axioms probability

end Green39RestrictedSumCatalogue
