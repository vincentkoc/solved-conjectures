import Green18CommutingTupleDensity
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Data.ZMod.Basic

/-! # Commuting generators and maps from a finite grid -/

namespace Green18CommutingGridMaps

open Fintype Green18CommutingTupleDensity

abbrev Grid (N r : ℕ) := Fin r → ZMod N
abbrev Maps (G : Type*) [Group G] [Fintype G] (r : ℕ) := Grid (card G) r →+ Additive G

noncomputable def line {G : Type*} [Group G] [Fintype G] (g : G) : ZMod (card G) →+ Additive G :=
  ZMod.lift (card G) ⟨zmultiplesHom _ (Additive.ofMul g),by
    change (card G : ℤ) • Additive.ofMul g = 0
    rw [natCast_zsmul]
    change g ^ card G = 1
    exact pow_card_eq_one⟩

theorem line_int {G : Type*} [Group G] [Fintype G] (g : G) (z : ℤ) :
    line g (z : ZMod (card G)) = z • Additive.ofMul g := ZMod.lift_coe _ _ z

theorem line_one {G : Type*} [Group G] [Fintype G] (g : G) :
    line g 1 = Additive.ofMul g := by simpa using line_int g 1

theorem line_commute {G : Type*} [Group G] [Fintype G] {g h : G} (c : Commute g h)
    (a b : ZMod (card G)) : AddCommute (line g a) (line h b) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  rw [line_int,line_int]
  exact (show AddCommute (Additive.ofMul g) (Additive.ofMul h) from c).zsmul_zsmul a b

noncomputable def encode {G : Type*} [Group G] [Fintype G] {r : ℕ} (t : Tuple G r) : Maps G r :=
  AddMonoidHom.noncommPiCoprod (fun i => line (t.1 i)) (fun i j _ a b => line_commute (t.2 i j) a b)

theorem encode_single {G : Type*} [Group G] [Fintype G] {r : ℕ} (t : Tuple G r) (i : Fin r) :
    encode t (Pi.single i 1) = Additive.ofMul (t.1 i) := by
  exact (AddMonoidHom.noncommPiCoprod_single (fun i => line (t.1 i)) i 1).trans (line_one _)

theorem encode_injective {G : Type*} [Group G] [Fintype G] {r : ℕ} :
    Function.Injective (encode (G := G) (r := r)) := by
  intro t u h
  apply Subtype.ext
  funext i
  have eq := congrArg (fun f : Maps G r => f (Pi.single i 1)) h
  rw [encode_single,encode_single] at eq
  exact congrArg Additive.toMul eq

theorem ext_basis {G : Type*} [Group G] [Fintype G] {r : ℕ} {f h : Maps G r}
    (q : ∀ i, f (Pi.single i 1) = h (Pi.single i 1)) : f=h := by
  apply AddMonoidHom.pi_ext
  intro i a
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
  have id : (Pi.single i (z : ZMod (card G)) : Grid (card G) r) = z • Pi.single i 1 := by
    ext j
    by_cases hj : j=i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [id,map_zsmul,map_zsmul,q]

end Green18CommutingGridMaps

#print axioms Green18CommutingGridMaps.encode_injective
#print axioms Green18CommutingGridMaps.ext_basis
