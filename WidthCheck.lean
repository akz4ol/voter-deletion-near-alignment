import Width
import ThreeCNF
open Aligned.Almost

private def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a :: as => let l := subsets as; l ++ l.map (a :: ·)

private def brute (v : Fin 2 → Nat → Bool) (q : Two.Goal (Fin 2)) (t : Nat → Nat) :=
  (List.range 3).filter fun d => (subsets (List.range 3)).any fun s =>
    s.length + d == 3 && Two.test q (direct v s (t s.length))

private def literals : List (Fin 2 × Bool) := [(0,true),(0,false),(1,true),(1,false)]
private def goals : List (Two.Goal (Fin 2)) :=
  (Clique.cross literals literals).map (fun p => [p]) ++
    [[], [((0,true),(1,true)),((0,false),(1,false))],
         [((0,true),(0,true)),((0,false),(0,false))]]

private def check3 (g : Clique.Graph 2) (expected : Bool) : Bool :=
  let f := Three.extend 2 2 id
  let u := Clique.survivors (Three.N 2 2) (Three.K 2) f
  let w := direct (Clique.votes (Three.N 2 2) (Three.K 2)) u (u.length/2)
  Three.sat w (Three.formula g 2) == expected

def main : IO Unit := do
  let mut count := 0
  for mask in List.range 64 do
    let v := fun (x : Fin 2) (i : Nat) => mask.testBit (2*i+x.val)
    for q in goals do
      for t in [fun m => m/2, fun _ => 0, fun m => m-1] do
        let ds := Two.solve v 3 1 q t
        unless ds == some (brute v q t) do
          throw (IO.userError s!"Mismatch for mask {mask}, target {q}, result {ds}")
        count := count+1
  unless check3 (fun i j => decide (i ≠ j)) true && check3 (fun _ _ => false) false do
    throw (IO.userError "3-CNF edge test failed")
  IO.println s!"Passed {count} exhaustive-panel comparisons and two 3-CNF edge checks."
