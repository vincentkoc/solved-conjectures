import Green18CommutingGridMaps
import Green18PrimitiveShear

/-! # A primitive direction leaves at most r free generator images -/

namespace Green18PrimitiveMapFibre

open Finset Fintype Green18CommutingGridMaps

variable {N r : ℕ}

def axis (i : Fin (r+1)) : Grid N (r+1) := Pi.single i 1

def generators (c : Fin r → ZMod N) (i : Fin r) : Grid N (r+1) :=
  axis i.succ - c i • axis 0

def lead (c : Fin r → ZMod N) (d : Grid N (r+1)) := d 0+∑ i, c i * d i.succ

theorem expand (c : Fin r → ZMod N) (d : Grid N (r+1)) :
    d = lead c d • axis 0 + ∑ i, d i.succ • generators c i := by
  ext j
  cases j using Fin.cases with
  | zero =>
    simp [lead,axis,generators,Finset.sum_apply,mul_comm]
  | succ j =>
    simp [lead,axis,generators,Finset.sum_apply,Pi.single_apply,Fin.succ_inj,mul_ite]

variable {G : Type*} [Group G] [Fintype G]

def equalInputs {s : ℕ} (f h : Maps G s) : Submodule (ZMod (card G)) (Grid (card G) s) where
  carrier := {x | f x=h x}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change f a=h a at ha
    change f b=h b at hb
    change f (a+b)=h (a+b)
    rw [map_add,map_add,ha,hb]
  smul_mem' z x hx := by
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective z
    change f _ = h _
    rw [Int.cast_smul_eq_zsmul,map_zsmul,map_zsmul]
    exact congrArg (n • ·) hx

theorem fixed {c : Fin r → ZMod (card G)} {d : Grid (card G) (r+1)} (hu : IsUnit (lead c d))
    {f h : Maps G (r+1)} (hd : f d=h d)
    (ht : ∀ i, f (generators c i)=h (generators c i)) : f=h := by
  let K := equalInputs f h
  have ht' (i) : generators c i ∈ K := ht i
  have hs : (∑ i, d i.succ • generators c i) ∈ K :=
    K.sum_mem (fun i _ => K.smul_mem _ (ht' i))
  have hv : lead c d • axis 0 ∈ K := by
    have hh : d ∈ K := hd
    rw [expand c d] at hh
    exact (K.add_mem_iff_left hs).mp hh
  obtain ⟨u,hu⟩ := hu
  have h0 : axis (N := card G) (r := r) 0 ∈ K := by
    have v := K.smul_mem (↑(u⁻¹) : ZMod (card G)) hv
    simpa only [←hu,smul_smul,Units.inv_mul,one_smul] using v
  apply ext_basis
  intro i
  change axis i ∈ K
  cases i using Fin.cases with
  | zero => exact h0
  | succ i => exact (K.sub_mem_iff_left (K.smul_mem _ h0)).mp (ht' i)

def Primitive [NeZero N] (d : Grid N (r+1)) : Prop :=
  ∀ p ∈ N.primeFactors, ¬∀ i, p ∣ (d i).val

theorem unit_lead [NeZero N] {d : Grid N (r+1)} (hd : Primitive d) :
    ∃ c : Fin r → ZMod N, IsUnit (lead c d) := by
  obtain ⟨c,h⟩ := Green18PrimitiveShear.unit_coefficient (NeZero.ne N) (d 0).val
    (fun i : Fin r => (d i.succ).val) (by simpa only [Primitive,Fin.forall_fin_succ] using hd)
  refine ⟨fun i => (c i : ZMod N),?_⟩
  simpa only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,lead] using
    (ZMod.isUnit_iff_coprime _ _).mpr h

theorem fibre_le {d : Grid (card G) (r+1)} (hd : Primitive d) (g : Additive G) :
    Nat.card {f : Maps G (r+1) // f d=g} ≤ card G ^ r := by
  obtain ⟨c,hc⟩ := unit_lead hd
  let code (f : {f : Maps G (r+1) // f d=g}) (i : Fin r) : G := (f.1 (generators c i)).toMul
  have inj : Function.Injective code := by
    intro f h eq
    apply Subtype.ext
    exact fixed hc (f.2.trans h.2.symm) (fun i => congrArg (fun z => Additive.ofMul (z i)) eq)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using
    (Nat.card_le_card_of_injective code inj)

end Green18PrimitiveMapFibre

#print axioms Green18PrimitiveMapFibre.fixed
#print axioms Green18PrimitiveMapFibre.fibre_le
