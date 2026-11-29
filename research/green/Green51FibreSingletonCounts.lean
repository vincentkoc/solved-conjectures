import Green51FibrePaths

/-! # Counting singleton fibres along a path of slope extensions -/

open Finset
open scoped Classical
namespace Green51FibreLaws
open Green51SlopeFibres

def oneTest (v : ℕ) : ℕ := if v=1 then 1 else 0
def single {m : ℕ} (p : Stage m) : ℕ := weighted p.label oneTest
def slots (b : ℕ → Bool) (i : ℕ) := 2^bits b i
def fieldSize (b : ℕ → Bool) (i : ℕ) := 2^width b i
def targets (b : ℕ → Bool) (i : ℕ) := 2^(2*bits b i-2)

theorem single_start : single seed=1 := by
  have atOne (w : Cube 0) : mass seed.label w=2 := (Subsingleton.elim w 0) ▸ seed.origin
  change (∑ w : Cube 0, oneTest (mass seed.label w/2)) = 1
  simp [atOne,oneTest]

theorem field_range (b : ℕ → Bool) (i : ℕ) :
    2 ≤ slots b i ∧ slots b i ≤ fieldSize b i ∧ fieldSize b i ≤ 2*slots b i := by
  have hi := bits_pos b i
  have lo : bits b i  ≤  width b i := Nat.le_add_right ..
  have up : width b i  ≤  bits b i+1 := by
    unfold width;cases b i <;> simp
  refine ⟨Nat.pow_le_pow_right (n:=2) (by decide) hi, Nat.pow_le_pow_right (by decide) lo,?_⟩
  have := Nat.pow_le_pow_right (n:=2) (by decide) up
  simpa [fieldSize,slots,pow_succ,Nat.mul_comm] using this

theorem single_next (b : ℕ → Bool) (i : ℕ) :
    single (stages b (i+1))+slots b i*(fieldSize b i-1) =
    (fieldSize b i)^2*single (stages b i) := by
  have e := stages_extend b i oneTest
  have range := field_range b i
  have nz : 1+fieldSize b i/2 ≠ 1 := by omega
  have test0 : oneTest (1+fieldSize b i/2)=0 := if_neg nz
  change single (stages b (i+1))+slots b i*(fieldSize b i-1)*oneTest 1 =
    (fieldSize b i)^2*single (stages b i)+slots b i*(fieldSize b i-1)*oneTest (1+fieldSize b i/2) at e
  simpa only [test0,show oneTest 1=1 by decide,mul_one,mul_zero,add_zero] using e

theorem slots_succ (b : ℕ → Bool) (i : ℕ) : slots b (i+1)=slots b i*fieldSize b i := by
  simp [slots,fieldSize,width,bits,pow_add]

theorem targets_succ (b : ℕ → Bool) (i : ℕ) : targets b (i+1)=targets b i*(fieldSize b i)^2 := by
  have pos := bits_pos b i
  have eq : 2*bits b (i+1)-2=(2*bits b i-2)+2*width b i := by
    simp only [bits,width];omega
  simp only [targets,eq,pow_add,fieldSize,pow_mul,Nat.mul_comm 2 (width b i)]

theorem targets_quad (b : ℕ → Bool) (i : ℕ) : 4*targets b i=(slots b i)^2 := by
  have pos := bits_pos b i
  have eq : 2+(2*bits b i-2)=bits b i*2 := by omega
  change 2^2*2^(2*bits b i-2)=(2^bits b i)^2
  rw [←pow_add,eq,pow_mul]

end Green51FibreLaws
#print axioms Green51FibreLaws.single_next
#print axioms Green51FibreLaws.targets_quad
