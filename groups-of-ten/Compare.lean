-- Lean 4.9.0. Executable file comparison, separate from the proofs.
import Inflation
import Seven
import Expansion

def labels {n : Nat} (B : List (List (Fin n))) : Expansion.Schedule :=
  B.map fun row => row.map Fin.val

-- Normalize only the generated rows. The disk rows must already be
-- formatted in increasing order. Keep multiplicities on both sides.
def compareFile (file : String) (B : Expansion.Schedule) : IO Unit := do
  let lines ← IO.FS.lines file
  let mut expected := #[]
  for row in B do
    let sorted := row.toArray.qsort (· < ·)
    expected := expected.push (String.intercalate " " (sorted.toList.map toString))
  unless lines.qsort (· < ·) == expected.qsort (· < ·) do
    throw (IO.userError ("Block mismatch in " ++ file))
  IO.println s!"{file} matches {lines.size} Lean blocks"

def main : IO Unit := do
  compareFile "blocks10-27.txt" (labels Inflation.small)
  compareFile "blocks50-27.txt" (labels Inflation.large)
  compareFile "blocks10-7.txt" (labels Seven.blocks)
  compareFile "blocks10-39.txt" (Expansion.large 5 9)
  compareFile "blocks10-47.txt" (Expansion.large 6 11)
  -- Cross-check the separate inputs used by the compiled checks.
  compareFile "blocks10-7.txt" Expansion.seven
  compareFile "blocks10-27.txt" Expansion.small27
  compareFile "blocks50-27.txt" Expansion.inflated
