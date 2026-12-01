import Erdos478DiscriminantCharacterTable
import Mathlib.Data.Fin.VecNotation

/-! The fourteen prime gap lengths, fourteen test primes, and their reduced discriminants. -/

namespace Erdos478.DiscriminantCharacters

def lengthAt : Fin 14 → ℕ := ![23,29,31,37,41,43,47,53,59,61,67,71,73,79]

def modulusAt : Fin 14 → ℕ := ![3,5,7,11,13,17,19,23,29,31,37,41,43,47]

def residues : Fin 14 → Fin 14 → ℕ := ![
  ![2,2,1,1,1,2,1,2,2,1,1,1,1,2],
  ![3,4,2,3,2,3,3,4,2,3,1,4,3,1],
  ![3,5,1,2,3,6,4,6,5,1,4,1,4,2],
  ![4,2,5,1,3,6,4,3,10,7,5,2,8,7],
  ![5,4,9,3,2,8,7,9,12,1,8,5,5,5],
  ![14,11,16,1,11,13,9,10,13,14,11,11,13,7],
  ![4,8,16,17,3,15,7,8,11,12,14,3,15,1],
  ![1,14,18,1,1,9,3,14,19,5,20,5,3,10],
  ![10,28,12,4,9,25,21,8,26,16,17,6,13,6],
  ![14,27,1,16,25,13,5,13,22,29,19,8,5,5],
  ![20,19,19,36,17,21,9,10,14,11,4,27,35,34],
  ![27,34,38,36,40,37,7,25,11,37,34,12,13,12],
  ![31,29,42,40,16,1,17,35,13,26,35,21,27,23],
  ![21,45,9,13,36,44,1,8,26,14,16,21,2,27]]

theorem prime_moduli (i : Fin 14) : (modulusAt i).Prime := by
  revert i
  decide +kernel

theorem degrees_increasing : StrictMono lengthAt := by decide +kernel

#print axioms prime_moduli
#print axioms degrees_increasing
end Erdos478.DiscriminantCharacters
