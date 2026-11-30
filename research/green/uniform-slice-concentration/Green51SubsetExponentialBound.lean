import Green51FiniteSliceTilt

/-! # Exponential moments under sampling without replacement -/

open scoped Pointwise

open Finset Real
namespace Green51UniformSliceConcentration
open scoped Classical BigOperators
variable {ι : Type*} [DecidableEq ι]

theorem exponential_slice (E : Finset ι) (k : ℕ) (w : Finset ι→ℝ) {L t : ℝ} (pos : 0≤L)
    (small : |t| * L≤1) (room : k≤E.card) (dif : swap_bound E k w L) :
    let S := E.powersetCard k
    (∑ A∈S,exp (t*w A))/S.card≤exp (k*(t*L)^2)*exp (t*((∑ A∈S,w A)/S.card)) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    dsimp only
    have past : k<E.card := room
    have prev := ih (completion E w) past.le (completion_swap E w pos dif)
    let S := E.powersetCard k
    let f := completion E w
    have dpos : (0:ℝ)<S.card := by
      dsimp [S];rw [card_powersetCard];exact_mod_cast Nat.choose_pos past.le
    have blk (A : Finset ι) (hA : A∈S) :
        completion E (fun B => exp (t*w B)) A≤exp ((t*L)^2)*exp (t*f A) := by
      obtain ⟨sub,eq⟩ := mem_powersetCard.mp hA
      have live : (E\A).Nonempty := by rw [←card_pos,card_sdiff_of_subset sub,eq];omega
      exact exponential_block (E\A) live (fun x => w (insert x A)) small (dif A sub (by omega))
    rw [mean_step E past (fun A => exp (t*w A)),mean_step E past w]
    calc _ ≤ (∑ A∈S,exp ((t*L)^2)*exp (t*f A))/S.card := div_le_div_of_nonneg_right (sum_le_sum blk) dpos.le
         _ = exp ((t*L)^2)*((∑ A∈S,exp (t*f A))/S.card) := by rw [←mul_sum,mul_div_assoc]
         _ ≤ exp ((t*L)^2)*(exp (k*(t*L)^2)*exp (t*((∑ A∈S,f A)/S.card))) :=
           mul_le_mul_of_nonneg_left prev (exp_pos _).le
         _ = _ := by rw [←mul_assoc,←exp_add];push_cast;congr 2 <;> ring

theorem centered_exponential (E : Finset ι) (k : ℕ) (w : Finset ι→ℝ) {L t : ℝ} (pos : 0≤L)
    (small : |t| * L≤1) (room : k≤E.card) (dif : swap_bound E k w L) :
    let S := E.powersetCard k
    let m := (∑ A∈S,w A)/S.card
    (∑ A∈S,exp (t*(w A-m)))/S.card≤exp (k*(t*L)^2) := by
  dsimp only
  let S := E.powersetCard k
  let m := (∑ A∈S,w A)/S.card
  let f (A : Finset ι) := w A-m
  have adj : swap_bound E k f L := by
    intro T sub sz x hx y hy;simpa [f] using dif T sub sz x hx y hy
  have d : (0:ℝ)<S.card := by dsimp [S];rw [card_powersetCard];exact_mod_cast Nat.choose_pos room
  have zero : (∑ A∈S,f A)/S.card=0 := by
    simp [f,m,sum_sub_distrib,mul_div_cancel₀ _ (ne_of_gt d),ne_of_gt d]
  have mgf := exponential_slice E k f pos small room adj
  change (∑ A∈S,exp (t*f A))/S.card≤exp (k*(t*L)^2)*exp (t*((∑ A∈S,f A)/S.card)) at mgf
  simpa only [zero,mul_zero,exp_zero,mul_one] using mgf

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.exponential_slice
#print axioms Green51UniformSliceConcentration.centered_exponential
