import Boxes
open Aligned.Almost Aligned.Almost.General Aligned.Almost.Membership

private def panels {k : Nat} (v : Fin k → Nat → Bool) (n : Nat)
    (allow : Nat → Bool) (test : (Fin k → Bool) → Bool) :=
  (choices (List.range n)).any fun u =>
    !u.isEmpty && allow (n-u.length) && test (direct v u (u.length/2))

def main : IO Unit := do
  let mut count := 0
  let supports := (choices (Clique.cross (slots 1) (List.range 4))).filter (·.length == 4)
  for p in ([[],[(0,0)],[(0,1),(0,3)],[(0,1),(1,3),(0,1)]] : List Program) do
    for mode in [true,false] do
      for d in List.range 5 do
        let ok := permitted mode d
        let out := circuit 1 p (instances triangle 3 1 ok)
        let actual := supports.any fun l => read (fun u => decide (u ∈ l)) out
        unless actual == panels triangle 3 ok (eval p) do
          throw (IO.userError s!"upper mismatch at {p} {mode} {d}")
        count := count+1
      for k in List.range 4 do
        let expected := (choices (List.finRange 3)).any fun l =>
          l.length == k && eval p (fun i => decide (i ∈ l))
        let actual := panels (Clique.votes 3 k) (3+(k+1)) (permitted mode (3-k))
          (fun w => read w (encode 3 k p))
        unless actual == expected do
          throw (IO.userError s!"lower mismatch at {p} {mode} {k}")
        count := count+1
  IO.println s!"Passed {count} circuit comparisons."
