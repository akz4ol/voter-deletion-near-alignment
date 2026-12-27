import Dichotomy
open Aligned.Almost Aligned.Almost.FixedWidth

-- Enumerate a clique by colors using only the actual edge and vertex labels.
private def transversal {b : Nat} (r : Nat) (vs : List (Vertex b)) :=
  let parts := (keys b r).map fun l => vs.filter fun u => color u.2 == l
  let rec go (picked : List (Vertex b)) : List (List (Vertex b)) → Bool
    | [] => true
    | part :: rest => part.any fun u => picked.all (edge u) && go (u :: picked) rest
  go [] parts

private def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | i::l => let sub := subsets l; sub ++ sub.map (i :: ·)

private def check {k : Nat} (v : Fin k → Nat → Bool) (n b r : Nat) (q : CNF (Fin k))
    (exactBudget : Bool) (d : Nat) : IO Unit := do
  unless q.all (fun p => decide (p.length ≤ r)) do throw (IO.userError "Invalid test width")
  let allow := Aligned.Almost.Membership.permitted exactBudget d
  let actual := if r ≤ 2 then decideSmall v n b q allow
    else transversal r (reduce v n b r q allow (· / 2))
  let expected := (subsets (List.range n)).any fun u =>
    !u.isEmpty && allow (n-u.length) && sat q (direct v u (u.length/2))
  unless actual == expected do
    throw (IO.userError s!"Mismatch at width {r}, budget {d}, exact={exactBudget}, q={q}")

def main : IO Unit := do
  let mut count := 0
  let v := fun (x : Fin 6) (i : Nat) =>
    if x.val % 2 == 0 then decide (i ≤ x.val/2) else decide (x.val/2 ≤ i)
  for r in List.range 7 do
    let long := ((List.finRange 6).take r).map fun i => (i, i.val % 2 == 0)
    let tests : List (CNF (Fin 6)) := if r == 0 then [[],[[]]] else
      [[long], [long,[(0,true)]], [long,[(0,false)],[(0,true)]], [[]], []]
    for q in tests do
      for mode in [false,true] do
        for d in [0,1,2] do
          check v 3 0 r q mode d
          count := count+1
  for mode in [false,true] do
    check triangle 3 1 4 [[(0,true),(1,true),(2,true),(2,true)]] mode 0
    check triangle 3 1 3 [[(0,true),(1,true),(2,true)]] mode 2
    count := count+2
  IO.println s!"Passed {count} direct panel comparisons across widths 0 through 6."
