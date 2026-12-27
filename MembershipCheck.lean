import Membership
open Aligned.Almost Aligned.Almost.Membership

-- This test operates only on vertices and edges, never on the vote decoder.
-- Once all single colors have been chosen, triple colors are fully joined.
private def transversal {b : Nat} (g : Graph b) : Bool :=
  let single := (slots b).map fun i => (g.left i).map fun x => (Sum.inl (i,x) : Node b)
  let joint := (cube (slots b)).map fun r => (g.right r).map fun x => (Sum.inr (r,x) : Node b)
  let compatible := fun (picked : List (Node b)) (u : Node b) => picked.all (edge u)
  let rec go (picked : List (Node b)) : List (List (Node b)) → Bool
    | [] => joint.all fun part => part.any (compatible picked)
    | part :: rest => part.any fun u =>
        compatible picked u && joint.all (fun other => other.any (edge u)) && go (u::picked) rest
  go [] single

private def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a::l => let s := subsets l; s ++ s.map (a :: ·)

private def brute {k : Nat} (v : Fin k → Nat → Bool) (n : Nat) (q : Formula (Fin k))
    (allow : Nat → Bool) :=
  (subsets (List.range n)).any fun u =>
    !u.isEmpty && allow (n-u.length) && accepts q (direct v u (u.length / 2))

private def compare {k : Nat} (v : Fin k → Nat → Bool) (n b : Nat)
    (q : Formula (Fin k)) (mode : Bool) (d : Nat) : IO Unit := do
  let allow := permitted mode d
  let g := reduce v n b q allow (· / 2)
  let actual := transversal g
  let expected := brute v n q allow
  unless actual == expected do
    throw (IO.userError s!"Graph mismatch n={n}, b={b}, exact={mode}, d={d}, q={q}")

def main : IO Unit := do
  let mut count := 0
  let goals : List (Formula (Fin 3)) :=
    [[], [((0,true),(1,true),(2,true))],
      [((0,false),(1,false),(2,true)),((0,true),(1,false),(2,false))],
      [((0,true),(0,true),(0,true)),((0,false),(0,false),(0,false))],
      [((0,true),(0,true),(0,true)),((2,true),(2,true),(2,true))]]
  for mode in [true,false] do
    for d in [0,1,2,3] do
      for q in goals do
        compare triangle 3 1 q mode d
        compare (fun x i => decide (i ≤ x.val)) 3 0 q mode d
        count := count + 2
  compare triangle 0 0 [] false 0
  compare triangle 1 1 [] false 1
  unless !(transversal (reduce triangle 3 0 [] (fun _ => true) (· / 2))) do
    throw (IO.userError "Invalid structural budget accepted")
  IO.println s!"Passed {count+2} graph/subset comparisons and one invalid-budget check."
