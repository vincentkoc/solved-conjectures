import Green51FrameCatalogue

/-! # A reusable certificate for a row of the frame extension table -/

open Finset Green51FrameRows Green51FrameCatalogue Green51FrameMaps
open Green51FrameObstructions Green51ExtensionBits Green51SystematicChecks
namespace Green51FrameRows

structure Evidence (extra : List ℕ) (next : List (List ℕ)) where
  gens : List ℕ
  roots : List Extension
  tape : List (ℕ × ℕ)
  distinct : (labels extra).Nodup
  bounded : (labels extra).all (· < 4096)=true
  auto : gens.all (fun c => imageOK (labels extra) (labels extra) (matrix (labels extra) c))=true
  images : roots.all (rootOK (labels extra) next)=true
  cover : bits (forbidden (labels extra)) |||
    run (gens.map (matrix (labels extra))) tape (bits (roots.map Extension.x))=2^4096-1

theorem Evidence.advances {extra : List ℕ} {next : List (List ℕ)} (r : Evidence extra next) :
    Advances extra next :=
  row r.gens r.roots r.tape r.distinct r.bounded r.auto r.images r.cover

end Green51FrameRows
#print axioms Green51FrameRows.Evidence.advances