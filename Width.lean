import TwoCNF
import Clique

namespace Aligned.Almost.Two

variable {k n b a : Nat} (v : Fin k → Nat → Bool) {c e ids : List Nat}

-- Relative to endpoint a, disagreement sets must form a chain.
def incl (a i j : Nat) :=
  (List.finRange k).all fun x => decide (v x j = v x a → v x i = v x a)
def comparable (a i j : Nat) := incl v a i j || incl v a j i
def conflict (a : Nat) (ids : List Nat) :=
  (Clique.cross ids ids).find? fun p => !(comparable v a p.1 p.2)

def Chain (a : Nat) (ids : List Nat) :=
  ∀ i ∈ ids, ∀ j ∈ ids, comparable v a i j = true

theorem relabel {i j z : Fin c.length} :
    comparable v c[z.val] c[i.val] c[j.val] =
    (before (restrictTo v c) z.val i j || before (restrictTo v c) z.val j i) := by
  simp [comparable,incl,before,restrictTo,List.getD]

theorem anchor (ne : 0 < c.length)
    (ok : ∃ l : List (Fin c.length), Arranges (restrictTo v c) l) :
    ∃ a ∈ c, Chain v a c := by
  obtain ⟨l,hl⟩ := ok
  obtain ⟨z,hz,ch⟩ := complete _ hl
  have bound : z < c.length := by have := List.mem_range.mp hz; omega
  refine ⟨c[z],List.getElem_mem bound,?_⟩
  intro i hi j hj
  obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨w,hw,rfl⟩ := List.mem_iff_getElem.mp hj
  rw [relabel v (i := ⟨u,hu⟩) (j := ⟨w,hw⟩) (z := ⟨z,bound⟩)]
  exact (chain_spec _ _).mp ch _ _

theorem accepted (ha : a ∈ ids) (no : conflict v a ids = none) (e : List Nat) :
    attempt v (ids,e) ≠ none := by
  obtain ⟨z,hz,rfl⟩ := List.mem_iff_getElem.mp ha
  have ch : chain (restrictTo v ids) ids.length z = true := by
    apply (chain_spec _ _).mpr
    intro i j
    rw [← relabel v (z := ⟨z,hz⟩)]
    have bad := List.find?_eq_none.mp no (ids[i.val],ids[j.val])
      ((Clique.cross_mem _ _ _).mpr ⟨List.getElem_mem _,List.getElem_mem _⟩)
    simpa using bad
  intro h
  exact (reject_iff _).mp (Option.map_eq_none_iff.mp h) ⟨_, sorted_ok _ ch⟩

-- At each conflict at least one endpoint must be removed. Test both choices.
def branches (a : Nat) : Nat → List Nat → List (List Nat × List Nat)
  | 0, l => [(l,[])]
  | b+1, l =>
    match conflict v a l with
    | none => [(l,[])]
    | some (i,j) =>
      ((branches a b (l.erase i)).map fun p => (p.1,i::p.2)) ++
      ((branches a b (l.erase j)).map fun p => (p.1,j::p.2))

theorem leaf_bound (a b : Nat) (l : List Nat) : (branches v a b l).length ≤ 2^b := by
  induction b generalizing l with
  | zero => simp [branches]
  | succ b ih =>
    rw [branches,Nat.pow_succ]
    split
    · simp only [List.length_cons,List.length_nil]
      have := Nat.two_pow_pos b
      omega
    · rename_i i j _
      simp only [List.length_append,List.length_map]
      have := ih (l.erase i)
      have := ih (l.erase j)
      omega

theorem conflict_spec {i j : Nat} (h : conflict v a ids = some (i,j)) :
    i ∈ ids ∧ j ∈ ids ∧ comparable v a i j = false := by
  have p := (Clique.cross_mem _ _ _).mp (List.mem_of_find?_eq_some h)
  exact ⟨p.1,p.2,by simpa using List.find?_some h⟩

theorem branches_ok (h : (c,e) ∈ branches v a b ids) :
    c.Sublist ids ∧ (c ++ e).Perm ids ∧ e.length ≤ b := by
  induction b generalizing c e ids with
  | zero => simp [branches] at h; obtain ⟨rfl,rfl⟩ := h; simp
  | succ b ih =>
    rw [branches] at h
    split at h
    · simp at h; obtain ⟨rfl,rfl⟩ := h; simp
    · rename_i i j con
      obtain ⟨hi,hj,_⟩ := conflict_spec v con
      have step {x : Nat} (hx : x ∈ ids) {u w : List Nat} (mem : (u,w) ∈ branches v a b (ids.erase x)) :
          u.Sublist ids ∧ (u ++ x :: w).Perm ids ∧ (x :: w).length ≤ b+1 := by
        obtain ⟨s,p,le⟩ := ih mem
        exact ⟨s.trans List.erase_sublist,List.perm_middle.trans
          ((p.cons x).trans (List.perm_cons_erase hx).symm),Nat.succ_le_succ le⟩
      simp only [List.mem_append,List.mem_map] at h
      rcases h with ⟨⟨u,w⟩,mem,pair⟩ | ⟨⟨u,w⟩,mem,pair⟩
      all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      · exact step hi mem
      · exact step hj mem

theorem branches_complete (ha : a ∈ c) (ch : Chain v a c) (sub : c.Sublist ids)
    (budget : ids.length ≤ c.length+b) :
    ∃ p ∈ branches v a b ids, attempt v p ≠ none := by
  induction b generalizing ids with
  | zero =>
    have eq := sub.eq_of_length (by have := sub.length_le; omega)
    subst ids
    refine ⟨(c,[]),by simp [branches],accepted v ha ?_ _⟩
    apply List.find?_eq_none.mpr
    rintro ⟨i,j⟩ mem
    obtain ⟨hi,hj⟩ := (Clique.cross_mem _ _ _).mp mem
    simp [ch i hi j hj]
  | succ b ih =>
    rw [branches]
    cases con : conflict v a ids with
    | none => exact ⟨(ids,[]),by simp,accepted v (sub.subset ha) con _⟩
    | some pair =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨hi,hj,bad⟩ := conflict_spec v con
      have step (x : Nat) (hx : x ∈ ids) (absent : x ∉ c) :
          ∃ p ∈ (branches v a b (ids.erase x)).map (fun p => (p.1,x::p.2)), attempt v p ≠ none := by
        have s := sub.erase x
        rw [List.erase_of_not_mem absent] at s
        obtain ⟨⟨u,w⟩,mem,ok⟩ := ih s (by rw [List.length_erase_of_mem hx]; omega)
        refine ⟨(u,x::w),List.mem_map.mpr ⟨(u,w),mem,rfl⟩,?_⟩
        intro bad2
        exact ok (Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mp bad2))
      by_cases e : i ∈ c
      · obtain ⟨p,mem,ok⟩ := step j hj (by intro f; rw [ch _ e _ f] at bad; contradiction)
        exact ⟨p,List.mem_append_right _ mem,ok⟩
      · obtain ⟨p,mem,ok⟩ := step i hi e
        exact ⟨p,List.mem_append_left _ mem,ok⟩

def candidates (n b : Nat) :=
  if n ≤ b then [([],List.range n)] else
    (List.range n).flatMap fun a => branches v a b (List.range n)

def findCore (n b : Nat) := (candidates v n b).findSome? (attempt v)

theorem candidate_ok (mem : (c,e) ∈ candidates v n b) :
    c.Sublist (List.range n) ∧ (c ++ e).Perm (List.range n) ∧ e.length ≤ b := by
  unfold candidates at mem
  split at mem
  · simp at mem
    obtain ⟨rfl,rfl⟩ := mem
    simp [‹n ≤ b›]
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp mem
    exact branches_ok v h

theorem found (h : findCore v n b = some (c,e)) :
    (c ++ e).Perm (List.range n) ∧ e.length ≤ b ∧ ∀ x, Ordered c.length (restrictTo v c x) := by
  obtain ⟨_,⟨u,w⟩,_,eq,yes,_⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨_,p,hb⟩ := candidate_ok v (show (u,w) ∈ candidates v n b by rw [eq]; simp)
  exact attempt_ok v p hb yes

theorem none_iff :
    findCore v n b = none ↔
    ¬ ∃ c, c.Sublist (List.range n) ∧ n ≤ c.length + b ∧
      ∃ l : List (Fin c.length), Arranges (restrictTo v c) l := by
  rw [findCore,List.findSome?_eq_none_iff]
  constructor
  · rintro bad ⟨c,sub,budget,ok⟩
    by_cases small : n ≤ b
    · have h := bad ([],List.range n) (by simp [candidates,small])
      have no : recognize (restrictTo v []) 0 = none := Option.map_eq_none_iff.mp h
      exact (reject_iff _).mp no ⟨[],by simp [Arranges,Ordered]⟩
    · obtain ⟨a,ha,ch⟩ := anchor v (by omega) ok
      obtain ⟨p,mem,good⟩ := branches_complete v ha ch sub (b := b) (by simpa using budget)
      exact good (bad p (by rw [candidates,if_neg small]; exact List.mem_flatMap.mpr ⟨a,sub.subset ha,mem⟩))
  · rintro bad ⟨u,w⟩ mem
    obtain ⟨s,p,hb⟩ := candidate_ok v mem
    have e := p.length_eq
    simp only [List.length_append,List.length_range] at e
    exact Option.map_eq_none_iff.mpr ((reject_iff _).mpr
      (fun ok => bad ⟨u,s,by omega,ok⟩))

def solve (n b : Nat) (q : Goal (Fin k)) (quota : Nat → Nat) :=
  (findCore v n b).map fun (c,e) =>
    search (restrictTo v c) q c.length (e.map fun i x => v x i) quota

theorem reject (q : Goal (Fin k)) (quota : Nat → Nat) :
    solve v n b q quota = none ↔
    ¬ ∃ c, c.Sublist (List.range n) ∧ n ≤ c.length + b ∧
      ∃ l : List (Fin c.length), Arranges (restrictTo v c) l := by
  rw [solve,Option.map_eq_none_iff,none_iff]

theorem correct {q : Goal (Fin k)} {quota : Nat → Nat} {ds : List Nat}
    (h : solve v n b q quota = some ds) (d : Nat) :
    d ∈ ds ↔ d < n ∧ ∃ u, u.Sublist (List.range n) ∧ u.length + d = n ∧
      test q (direct v u (quota u.length)) = true := by
  obtain ⟨⟨u,w⟩,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p,_,ord⟩ := found v hu
  dsimp only
  rw [search_eq _ _ ord]
  exact split_counts_iff v p ord d

#guard solve triangle 3 0 [((0,true),(1,false))] (· / 2) == none
#guard solve triangle 3 1 [((0,true),(1,true))] (· / 2) == some [2]
#guard solve triangle 3 3 [((0,true),(1,true))] (· / 2) == some [2]
#guard solve triangle 0 0 [] (· / 2) == some []

end Aligned.Almost.Two
