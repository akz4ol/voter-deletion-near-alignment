import Clique
open Aligned.Almost Aligned.Almost.Clique

-- Independent enumeration. No calls to the aligned solver or rank decoder.
private def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as => let r := subsets as; r ++ r.map (a :: ·)

private def graphOf (n mask : Nat) : Graph n := fun u v =>
  let a := min u.val v.val
  let b := max u.val v.val
  decide (a ≠ b) && mask.testBit (b*(b-1)/2 + a)

private def check (n k mask : Nat) : Bool :=
  let g := graphOf n mask
  let clique := (subsets (List.finRange n)).any fun s =>
    s.length == k && s.all fun i => s.all fun j => i == j || g i j
  let out := build g k
  let sizes := ((subsets (List.range out.rows.length)).filter fun s =>
    s.length + out.budget ≥ out.rows.length && !s.isEmpty &&
    accepts out.formula (direct (lookup out) s (s.length/2))).map List.length
  (clique == !sizes.isEmpty) && sizes.all (· == 2*k+1)

def main : IO Unit := do
  let mut count := 0
  for n in List.range 5 do
    for k in List.range (n+1) do
      for mask in List.range (2^(n*(n-1)/2)) do
        unless check n k mask do
          throw (IO.userError s!"Mismatch at n={n}, k={k}, mask={mask}")
        count := count + 1
  IO.println s!"Passed {count} graph and clique-size combinations."
