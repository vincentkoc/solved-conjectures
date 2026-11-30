import CunninghamPeriodicLargeSieve
import CunninghamTensorSieveEnergy

/-! Mean-square sampling of centered functions on pairwise coprime residue rings. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Finset CunninghamChain.CyclicSieve
open scoped Classical
noncomputable section

theorem sample_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)] (cop : Pairwise (fun i j => (q i).Coprime (q j)))
    (v : (i : ι) → ZMod (q i) → ℝ) (w : ι → ℝ)
    (center : ∀ i, ∑ x, v i x = 0) (energy : ∀ i, ∑ x, (v i x)^2 = q i*w i)
    (Y X A : ℕ) (size : ∀ i, q i ≤ Y) :
    ∑ n ∈ range X, (∑ i, v i ((A+n:ℕ):ZMod (q i)))^2 ≤
      2*((X:ℝ)+2*(Y^2:ℕ)*harmonic (Y^2)) * ∑ i,w i := by
  let M := ∏ i, q i
  have mp : 0 < M := prod_pos fun i _ => NeZero.pos (q i)
  let : NeZero M := ⟨mp.ne'⟩
  let e := ZMod.prodEquivPi q cop
  let f (i : ι) (x : ZMod M) : ℂ := (v i (e (A+x) i) : ℂ)
  let F (x : ZMod M) := ∑ i, v i (e (A+x) i)
  have period (i : ι) (x : ZMod M) : f i (x+(q i:ZMod M)) = f i x := by
    have zero : ((q i:ℕ):ZMod (q i))=0 := ZMod.natCast_self _
    dsimp only [f]
    rw [←add_assoc,map_add,map_natCast]
    change (v i (e (A+x) i + (q i:ZMod (q i))):ℂ) = _
    rw [zero,add_zero]
  have samp := periodic_sampling (univ:Finset ι) f q Y X
    (fun i _ => ⟨NeZero.pos _,size i⟩) (fun i _ => period i)
  have norm (x : ZMod M) : ‖∑ i, f i x‖^2 = (F x)^2 := by
    change ‖∑ i, ((v i (e (A+x) i):ℝ):ℂ)‖^2 = _
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [norm] at samp
  let sing : ι ↪ Finset ι := ⟨fun i => {i},fun _ _ eq => singleton_injective eq⟩
  have sing_apply (i : ι) : sing i = {i} := rfl
  have tensors (x : (i : ι) → ZMod (q i)) :
      ∑ T ∈ univ.map sing,tensor T v x = ∑ i, v i (x i) := by simp [sing_apply,tensor]
  have moment := tensor_energy v w center (fun i => by simpa only [ZMod.card] using energy i) (univ.map sing)
  simp only [tensors] at moment
  have hsum : ∑ x : ZMod M, (F x)^2 = (M:ℝ)*∑ i,w i := by
    change (∑ x : ZMod M, (∑ i, v i (e ((A:ZMod M)+x) i))^2) = _
    rw [show (∑ x : ZMod M, (∑ i, v i (e ((A:ZMod M)+x) i))^2) =
        ∑ x : ZMod M, (∑ i, v i (e x i))^2 from
      Equiv.sum_comp (Equiv.addLeft (A:ZMod M)) (fun x => (∑ i, v i (e x i))^2)]
    trans ∑ x : ((i : ι) → ZMod (q i)), (∑ i, v i (x i))^2
    · exact Equiv.sum_comp e.toEquiv (fun x => (∑ i, v i (x i))^2)
    · simpa [M,sing_apply,ZMod.card] using moment
  rw [hsum] at samp
  have val (n : ℕ) : F (n:ZMod M)=∑ i, v i ((A+n:ℕ):ZMod (q i)) := by
    dsimp only [F]
    rw [←Nat.cast_add,map_natCast]
    rfl
  simp only [val] at samp
  apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ (by exact_mod_cast mp)
  exact samp.trans_eq (by ring)

#print axioms sample_variance
end
end Arxiv.«2211.10788».HosoyaDetectorSieve
