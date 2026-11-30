import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Uniform sampling by adding one point to a smaller subset -/

open scoped Pointwise

open Finset
namespace Green51UniformSliceConcentration
open scoped Classical BigOperators
variable {ι : Type*} [DecidableEq ι]

theorem extension_sum (E : Finset ι) (k : ℕ) (w : Finset ι→ℝ) :
    (∑ A∈E.powersetCard k, ∑ x∈E\A, w (insert x A))=
      (k+1:ℕ)*(∑ B∈E.powersetCard (k+1),w B) := by
  classical
  calc _ = ∑ B∈E.powersetCard (k+1), ∑ _x∈B,w B := by
             rw [sum_sigma',sum_sigma']
             refine sum_bij' (fun p _ => (⟨insert p.2 p.1,p.2⟩ : Σ _ : Finset ι, ι))
               (fun p _ => (⟨p.1.erase p.2,p.2⟩ : Σ _ : Finset ι, ι)) ?_ ?_ ?_ ?_ ?_
             · rintro ⟨A,x⟩ hx
               change (⟨insert x A,x⟩ : Σ _ : Finset ι, ι)∈_
               obtain ⟨hi,hx⟩ := mem_sigma.mp hx
               obtain ⟨sub,sz⟩ := mem_powersetCard.mp hi
               obtain ⟨inside,out⟩ := mem_sdiff.mp hx
               change x∉A at out
               change A.card=k at sz
               exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset inside sub,by simp [out,sz]⟩,mem_insert_self ..⟩
             · rintro ⟨B,x⟩ hx
               obtain ⟨hi,hx⟩ := mem_sigma.mp hx
               obtain ⟨sub,sz⟩ := mem_powersetCard.mp hi
               change ((⟨B.erase x,x⟩ : Σ _ : Finset ι, ι)∈_)
               change x∈B at hx
               change B.card=k+1 at sz
               exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans sub,by rw [card_erase_of_mem hx,sz];omega⟩,
                 mem_sdiff.mpr ⟨sub hx,notMem_erase _ _⟩⟩
             · rintro ⟨A,x⟩ hx
               simp [erase_insert (mem_sdiff.mp (mem_sigma.mp hx).2).2]
             · rintro ⟨B,x⟩ hx
               simp [insert_erase (mem_sigma.mp hx).2]
             · intros;rfl
       _ = _ := by
             rw [mul_sum]
             apply sum_congr rfl
             intro B hB
             simp [(mem_powersetCard.mp hB).2]

noncomputable def completion (E : Finset ι) (w : Finset ι→ℝ) (A : Finset ι) : ℝ :=
  (∑ x∈E\A,w (insert x A))/(E\A).card

theorem mean_step (E : Finset ι) {k : ℕ} (room : k<E.card) (w : Finset ι→ℝ) :
    (∑ B∈E.powersetCard (k+1),w B)/(E.powersetCard (k+1)).card=
      (∑ A∈E.powersetCard k,completion E w A)/(E.powersetCard k).card := by
  let d := E.card-k
  have denom (A : Finset ι) (hA : A∈E.powersetCard k) : (E\A).card=d := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hA).1,(mem_powersetCard.mp hA).2]
  have sum_comp : (∑ A∈E.powersetCard k,completion E w A)=
      (∑ A∈E.powersetCard k,∑ x∈E\A,w (insert x A))/d := by
    rw [sum_div]
    exact sum_congr rfl fun A hA => by simp [completion,denom A hA]
  have wt := extension_sum E k (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at wt
  have sizes : (∑ A∈E.powersetCard k, ((E\A).card:ℝ))=(E.powersetCard k).card*d := by
    calc _ = ∑ _A∈E.powersetCard k, (d:ℝ) := sum_congr rfl fun A hA => by rw [denom A hA]
         _ = _ := by simp
  rw [sizes] at wt
  have p0 : 0<((E.powersetCard k).card:ℝ) := by rw [card_powersetCard];exact_mod_cast Nat.choose_pos room.le
  have p1 : 0<((E.powersetCard (k+1)).card:ℝ) := by rw [card_powersetCard];exact_mod_cast Nat.choose_pos room
  have dp : 0<(d:ℝ) := by exact_mod_cast Nat.sub_pos_of_lt room
  rw [sum_comp,extension_sum,div_div,div_eq_div_iff (ne_of_gt p1) (by positivity)]
  nlinarith only [congrArg (fun x : ℝ => x*(∑ B∈E.powersetCard (k+1),w B)) wt]

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.extension_sum
#print axioms Green51UniformSliceConcentration.completion
#print axioms Green51UniformSliceConcentration.mean_step
