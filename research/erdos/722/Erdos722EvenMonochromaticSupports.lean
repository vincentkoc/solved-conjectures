import Erdos722LocalSimpleEditParity

/-! # Even monochromatic masks and their scalar supports -/
namespace Erdos722.EditRadius
open Finset FourPoint IndexTwoMotions IndexFourMotions PlaneSpectrum
open scoped Classical
noncomputable section

theorem even_mono {I : Type*} [Fintype I] [DecidableEq I] {c : Fibre} (hc : c≠0) (S : Finset I) :
    EvenMask (monoMask c S) ↔ Even S.card := by
  have value (w : Fibre) : form (monoMask c S) (fun _ => w)=(S.card : ZMod 2)*dot c w := by
    change (∑ i,dot (monoMask c S i) w)=_
    calc _=∑ i,if i∈S then dot c w else 0 := by
            apply sum_congr rfl
            intro i _
            by_cases e : i∈S <;> simp [monoMask,e,dot]
         _=_ := by simp [nsmul_eq_mul]
  obtain ⟨v,one⟩ := (by decide +kernel : ∀ c : Fibre,c≠0 → ∃ w : Fibre,dot c w=1) c hc
  exact ⟨fun h => ZMod.natCast_eq_zero_iff_even.mp (by simpa only [value,one,mul_one] using h v),
    fun h w => by rw [value,h.natCast_zmod_two,zero_mul]⟩

def extendSupport {d : ℕ} (S : Finset (Fin d)) : Finset (Option (Fin d)) :=
  if Even S.card then S.map Function.Embedding.some else S.insertNone

theorem erase_extend {d : ℕ} (S : Finset (Fin d)) : (extendSupport S).eraseNone=S := by
  unfold extendSupport
  split <;> simp

theorem extend_even {d : ℕ} (S : Finset (Fin d)) : Even (extendSupport S).card := by
  unfold extendSupport
  split <;> simp_all

theorem extend_erase {d : ℕ} (S : Finset (Option (Fin d))) (ev : Even S.card) :
    extendSupport S.eraseNone=S := by
  unfold extendSupport
  by_cases z : none∈S
  · have pos := card_pos.mpr (show S.Nonempty from ⟨none,z⟩)
    have odd : ¬Even S.eraseNone.card := by
      rw [card_eraseNone_of_mem z,Nat.even_iff]
      rw [Nat.even_iff] at ev
      omega
    simp [odd,z]
  · simp [card_eraseNone_of_not_mem z,ev,z]

def evenSupports (d : ℕ) := ((univ : Finset (Finset (Option (Fin d)))).filter fun S => Even S.card).erase ∅

theorem even_support_count (d : ℕ) : (evenSupports d).card=2^d-1 := by
  let all := (univ : Finset (Finset (Option (Fin d)))).filter fun S => Even S.card
  have eq : all=(univ : Finset (Finset (Fin d))).image extendSupport := by
    ext S
    simp only [all,mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun h => ⟨S.eraseNone,extend_erase S h⟩,fun ⟨T,e⟩ => e ▸ extend_even T⟩
  change (all.erase ∅).card=_
  rw [card_erase_of_mem (show ∅∈all by simp [all]),eq,card_image_of_injective _ (fun x y h => (erase_extend x).symm.trans ((congrArg Finset.eraseNone h).trans (erase_extend y)))]
  simp

#print axioms even_mono
#print axioms even_support_count
end
end Erdos722.EditRadius
