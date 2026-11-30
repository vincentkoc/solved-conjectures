import Green16BinaryDigitCollisions

/-! # Carry-free integer encoding of the binary Zhao equation -/

namespace Green16CarryFreeZhaoEncoding

open Green16BinaryDigitCollisions

def value (b : ℕ) {n : ℕ} (f : Fin n → ℕ) := Nat.ofDigits b (List.ofFn f)

def code (b : ℕ) {n : ℕ} (x : Word n) := value b (fun i => (x i).val)+1

theorem inj_value {b n : ℕ} (hb : 1<b) {f g : Fin n → ℕ}
    (hf : ∀ i,f i<b) (hg : ∀ i,g i<b) (e : value b f=value b g) : f=g := by
  have h := Nat.ofDigits_inj_of_len_eq hb (L1 := List.ofFn f) (L2 := List.ofFn g)
    (by simp) (by simpa using hf) (by simpa using hg) e
  exact List.ofFn_injective h

theorem injective {b n : ℕ} (hb : 1<b) : Function.Injective (code b (n := n)) := by
  intro x y h
  have hx (i : Fin n) : (x i).val<b := lt_of_lt_of_le (x i).val_lt hb
  have hy (i : Fin n) : (y i).val<b := lt_of_lt_of_le (y i).val_lt hb
  have e := inj_value hb hx hy (Nat.add_right_cancel h)
  exact funext fun i => ZMod.val_injective _ (congrFun e i)

theorem bounds {b n : ℕ} (hb : 1<b) (x : Word n) : code b x ∈ Finset.Icc 1 (b^n) := by
  have h := Nat.ofDigits_lt_base_pow_length (b := b) (l := List.ofFn (fun i => (x i).val)) hb
    (by simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff];
        exact fun i => lt_of_lt_of_le (x i).val_lt hb)
  simp only [List.length_ofFn] at h
  exact Finset.mem_Icc.mpr ⟨by simp [code],h⟩

theorem value_step (b : ℕ) {n : ℕ} (f : Fin (n+1) → ℕ) :
    value b f = f 0+b*value b (fun i => f i.succ) := by
  simp [value,List.ofFn_succ,Nat.ofDigits_cons]

theorem linear (b : ℕ) {n : ℕ} (x y z : Fin n → ℕ) :
    value b (fun i => x i+2*y i+3*z i)=value b x+2*value b y+3*value b z := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp only [value_step]
    rw [ih]
    ring

theorem encoded_iff {b n : ℕ} (hb : 7≤b) (x y z u v w : Word n) :
    code b x+2*code b y+3*code b z=code b u+2*code b v+3*code b w ↔
      diff x u=diff y v ∧ diff x u=diff w z := by
  rw [←collision]
  have small (a c d : Word n) (i) : weighted a c d i<b := by
    have := (a i).val_lt; have := (c i).val_lt; have := (d i).val_lt
    unfold weighted
    omega
  have eq (a c d : Word n) : code b a+2*code b c+3*code b d=value b (weighted a c d)+6 := by
    unfold code weighted
    rw [linear]
    ring
  rw [eq,eq,Nat.add_right_cancel_iff]
  exact ⟨inj_value (by omega) (small x y z) (small u v w),congrArg (value b)⟩

end Green16CarryFreeZhaoEncoding

#print axioms Green16CarryFreeZhaoEncoding.encoded_iff
