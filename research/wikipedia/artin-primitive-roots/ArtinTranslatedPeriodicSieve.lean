import CunninghamPeriodicLargeSieve
import CunninghamTensorSieveEnergy

/-! The translated mean-square sieve for a sum of centered local functions. -/

set_option pp.fullNames true

open Finset CunninghamChain.CyclicSieve
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

theorem independent_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (v : (i : ι) → α i → ℝ) (w : ι → ℝ)
    (center : ∀ i, ∑ a, v i a = 0)
    (energy : ∀ i, ∑ a, (v i a)^2 = Fintype.card (α i)*w i) :
    ∑ x : ((i : ι) → α i), (∑ i, v i (x i))^2 =
      (∏ i, (Fintype.card (α i):ℝ)) * ∑ i, w i := by
  classical
  let D := (univ : Finset ι).image (fun i => ({i}:Finset ι))
  have sing : Function.Injective (fun i : ι => ({i}:Finset ι)) := by
    intro i j e
    simpa using e
  have eq := tensor_energy v w center energy D
  have collapse (g : Finset ι → ℝ) : ∑ T ∈ D, g T = ∑ i, g {i} := by
    unfold D
    rw [sum_image]
    exact sing.injOn
  simpa only [collapse,tensor,prod_singleton] using eq

theorem translated_sampling {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ i, NeZero (q i)] (cop : Pairwise (fun i j => (q i).Coprime (q j)))
    (v : (i : ι) → ZMod (q i) → ℝ) (w : ι → ℝ)
    (center : ∀ i, ∑ a, v i a = 0)
    (energy : ∀ i, ∑ a, (v i a)^2 = (q i:ℝ)*w i)
    (Y H : ℕ) (size : ∀ i, q i ≤ Y) (A : ℤ) :
    ∑ n ∈ range H, (∑ i, v i ((A:ZMod (q i)) + n))^2 ≤
      2*((H:ℝ)+2*(Y^2:ℕ)*harmonic (Y^2)) * ∑ i, w i := by
  classical
  let M := ∏ i, q i
  have mp : 0 < M := prod_pos fun i _ => NeZero.pos (q i)
  let _ : NeZero M := ⟨mp.ne'⟩
  let e := ZMod.prodEquivPi q cop
  let F (x : ZMod M) := ∑ i, v i (e x i)
  let f (i : ι) (x : ZMod M) : ℂ := (v i (e ((A:ZMod M)+x) i):ℝ)
  have per (i : ι) (x : ZMod M) : f i (x+(q i:ZMod M))=f i x := by
    simp only [f,← add_assoc,map_add,map_natCast,Pi.add_apply,Pi.natCast_apply]
    simp
  have samp := periodic_sampling univ f q Y H (fun i _ => ⟨NeZero.pos _,size i⟩) (fun i _ => per i)
  have norm (x : ZMod M) : ‖∑ i, f i x‖^2 = (F ((A:ZMod M)+x))^2 := by
    dsimp only [f,F]
    rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [norm] at samp
  have whole : ∑ x : ZMod M, (F ((A:ZMod M)+x))^2 = (M:ℝ) * ∑ i, w i := by
    calc
      _ = ∑ x : ZMod M, (F x)^2 := Equiv.sum_comp (Equiv.addLeft (A:ZMod M)) _
      _ = ∑ x : ((i : ι) → ZMod (q i)), (∑ i, v i (x i))^2 :=
        Equiv.sum_comp e.toEquiv (fun x => (∑ i, v i (x i))^2)
      _ = _ := by
        simpa only [ZMod.card,M,Nat.cast_prod] using independent_energy v w center
          (fun i => by simpa only [ZMod.card] using energy i)
  rw [whole,mul_left_comm] at samp
  have bound := (mul_le_mul_iff_right₀ (show (0:ℝ)<M by exact_mod_cast mp)).mp samp
  simpa [F,map_add] using bound

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.independent_energy
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.translated_sampling

end ArtinPrimitiveRootsConjecture.TranslatedVariance
