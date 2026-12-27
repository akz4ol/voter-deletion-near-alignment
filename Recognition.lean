import Aligned

namespace Aligned

variable {k n : Nat} (v : Fin k → Nat → Bool)

-- A list of original judge IDs, in rank order. Out-of-range ranks are unused.
def idAt (l : List (Fin n)) (i : Nat) : Nat :=
  if h : i < l.length then l[i].val else 0

def Arranges (l : List (Fin n)) : Prop :=
  l.Perm (List.finRange n) ∧ ∀ x, Ordered n (v x ∘ idAt l)

-- Order by inclusion of the issues on which a judge disagrees with anchor a.
def before (a : Nat) (i j : Fin n) : Bool :=
  (List.finRange k).all fun x => decide (v x j.val = v x a → v x i.val = v x a)

theorem before_spec (a : Nat) (i j : Fin n) :
    before v a i j = true ↔ ∀ x, v x j.val = v x a → v x i.val = v x a := by
  simp only [decide_eq_true_eq, true_implies, before, List.all_eq_true, List.mem_finRange]

def chain (n a : Nat) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    before v a i j || before v a j i

theorem chain_spec (a : Nat) :
    chain v n a = true ↔ ∀ i j : Fin n, (before v a i j || before v a j i) = true := by
  simp only [chain, List.all_eq_true, List.mem_finRange, true_implies]

def arrange (n a : Nat) := (List.finRange n).mergeSort (before v a)

theorem sorted_ok {a : Nat} (h : chain v n a = true) : Arranges v (arrange v n a) := by
  have perm := List.mergeSort_perm (List.finRange n) (before v a)
  refine ⟨perm, ?_⟩
  have trans : ∀ i j l : Fin n, before v a i j = true → before v a j l = true →
      before v a i l = true := by
    simp only [before_spec]
    exact fun _ _ _ p q x hx => p x (q x hx)
  have pairs := List.pairwise_iff_getElem.mp
    (List.pairwise_mergeSort trans ((chain_spec v a).mp h) (List.finRange n))
  have len : (arrange v n a).length = n := by
    rw [arrange, perm.length_eq, List.length_finRange]
  intro x
  have last : ∀ i j, i ≤ j → j < n →
      v x (idAt (arrange v n a) j) = v x a → v x (idAt (arrange v n a) i) = v x a := by
    intro i j ij hj
    rcases Nat.eq_or_lt_of_le ij with rfl | lt
    · exact id
    have hi' : i < (arrange v n a).length := by omega
    have hj' : j < (arrange v n a).length := by omega
    simp only [idAt, dif_pos hi', dif_pos hj']
    exact (before_spec v a _ _).mp (pairs i j hi' hj' lt) x
  cases e : v x a with
  | true => left; simpa [Function.comp_def, e] using last
  | false =>
    right
    intro i j ij hj
    simp only [Function.comp_apply]
    have := last i j ij hj
    rw [e] at this
    grind

private theorem anchor_prefix {p : Nat → Bool} (h : Ordered n p)
    {i j : Nat} (ij : i ≤ j) (hj : j < n) (e : p j = p 0) : p i = p 0 := by
  apply Bool.eq_iff_iff.mpr
  rcases h with down | up
  · have := down i j ij hj
    have := down 0 i (by omega) (by omega)
    grind
  · have := up i j ij hj
    have := up 0 i (by omega) (by omega)
    grind

theorem complete {l : List (Fin n)} (hl : Arranges v l) :
    ∃ a ∈ List.range (max n 1), chain v n a = true := by
  have len : l.length = n := by rw [hl.1.length_eq, List.length_finRange]
  refine ⟨idAt l 0, List.mem_range.mpr ?_, (chain_spec v _).mpr ?_⟩
  · unfold idAt
    split
    · apply Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_max_left _ _)
    · omega
  · intro u w
    have locate : ∀ z : Fin n, ∃ i, i < n ∧ idAt l i = z.val := by
      intro z
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (hl.1.mem_iff.mpr (List.mem_finRange z))
      exact ⟨i, by omega, by simp [idAt,hi]⟩
    obtain ⟨i,hi,ei⟩ := locate u
    obtain ⟨j,hj,ej⟩ := locate w
    rw [Bool.or_eq_true, before_spec, before_spec, ← ei, ← ej]
    rcases Nat.le_total i j with le | le
    · exact Or.inl fun x => anchor_prefix (hl.2 x) le hj
    · exact Or.inr fun x => anchor_prefix (hl.2 x) le hi

-- One extra anchor handles n = 0. No vote outside the profile is needed
-- when a real endpoint exists.
def recognize (n : Nat) : Option (List (Fin n)) :=
  ((List.range (max n 1)).find? (chain v n)).map (arrange v n)

theorem sound {l : List (Fin n)} (h : recognize v n = some l) : Arranges v l := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  exact sorted_ok v (List.find?_some ha)

theorem reject_iff : recognize v n = none ↔ ¬ ∃ l : List (Fin n), Arranges v l := by
  constructor
  · intro h ⟨l,hl⟩
    obtain ⟨a,ha,hc⟩ := complete v hl
    exact List.find?_eq_none.mp (Option.map_eq_none_iff.mp h) a ha hc
  · intro bad
    cases h : recognize v n with
    | none => rfl
    | some l => exact False.elim (bad ⟨l,sound v h⟩)

end Aligned

namespace Aligned

variable {k n m t : Nat} (v : Fin k → Nat → Bool)

def tally (s : List (Fin n)) (t : Nat) (x : Fin k) : Bool :=
  decide (t < s.countP (fun i => v x i.val))

private theorem tally_eq {l s : List (Fin n)} {f : Nat → Nat}
    (len : s.length = m)
    (eqn : ∀ i (hi : i < s.length), s[i].val = idAt l (f i)) :
    tally v s t = outcome (fun x => v x ∘ idAt l) m t f := by
  have e : s.map Fin.val = (List.range m).map (idAt l ∘ f) := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    exact eqn i (by simpa using hi)
  funext x
  have count := congrArg (List.countP (v x)) e
  simp only [List.countP_map] at count
  exact congrArg (fun c => decide (t < c)) count

private theorem panel_sublist {l : List (Fin n)} (len : l.length = n)
    {f : Nat → Nat} (h : Panel n m f) :
    ∃ s, s.Sublist l ∧ s.length = m ∧
      tally v s t = outcome (fun x => v x ∘ idAt l) m t f := by
  let ranks := List.ofFn (fun i : Fin m => (⟨f i.val, by rw [len]; exact h.1 _ i.isLt⟩ : Fin l.length))
  have pw : ranks.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    simp only [ranks, List.getElem_ofFn, Fin.mk_lt_mk]
    exact h.2 i j ij (by simpa [ranks] using hj)
  refine ⟨_, List.map_getElem_sublist (l := l) pw, by simp [ranks], tally_eq v (by simp [ranks]) ?_⟩
  intro i hi
  have bound : f i < l.length := by rw [len]; exact h.1 i (by simpa [ranks] using hi)
  simp [ranks, idAt, bound]

private theorem sublist_panel {l s : List (Fin n)} (len : l.length = n)
    (h : s.Sublist l) (size : s.length = m) :
    ∃ f, Panel n m f ∧ tally v s t = outcome (fun x => v x ∘ idAt l) m t f := by
  obtain ⟨r,rfl,pw⟩ := List.sublist_eq_map_getElem h
  simp only [List.length_map] at size
  let f := fun i => if hi : i < r.length then r[i].val else 0
  refine ⟨f, ⟨?_,?_⟩, tally_eq v (by simp [size]) ?_⟩
  · intro i hi
    have b : i < r.length := by omega
    simp only [f, dif_pos b]
    exact Nat.lt_of_lt_of_eq r[i].isLt len
  · intro i j ij hj
    have b : i < r.length := by omega
    have c : j < r.length := by omega
    simp only [f, dif_pos b, dif_pos c]
    exact List.pairwise_iff_getElem.mp pw i j b c ij
  · intro i hi
    simp only [List.length_map] at hi
    simp [idAt, f, hi, r[i].isLt]

def solve (n : Nat) (target : (Fin k → Bool) → Bool) (quota : Nat → Nat) :=
  (recognize v n).map fun l => counts (fun x => v x ∘ idAt l) target n quota

-- State feasibility directly on the original input, independently of the order found.
theorem solve_spec {ds : List Nat} {target : (Fin k → Bool) → Bool} {quota : Nat → Nat}
    (ok : ∀ m, 0 < m → quota m < m) (h : solve v n target quota = some ds) (d : Nat) :
    d ∈ ds ↔ d < n ∧ ∃ s, s.Sublist (List.finRange n) ∧ s.length = n-d ∧
      target (tally v s (quota (n-d))) = true := by
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨perm,ord⟩ := sound v hl
  have len : l.length = n := by rw [perm.length_eq, List.length_finRange]
  rw [counts_spec ord target quota ok]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,hf,yes⟩
    obtain ⟨s,hs,size,e⟩ := panel_sublist v (t := quota (n-d)) len hf
    obtain ⟨u,p,sub⟩ := List.exists_perm_sublist hs perm
    have same : tally v u (quota (n-d)) = tally v s (quota (n-d)) := by
      funext x
      unfold tally
      rw [p.countP_eq]
    exact ⟨u,sub,p.length_eq.trans size, by rw [same,e]; exact yes⟩
  · rintro ⟨s,hs,size,yes⟩
    obtain ⟨u,p,sub⟩ := List.exists_perm_sublist hs perm.symm
    obtain ⟨f,hf,e⟩ := sublist_panel v (t := quota (n-d)) len sub (p.length_eq.trans size)
    have same : tally v u (quota (n-d)) = tally v s (quota (n-d)) := by
      funext x
      unfold tally
      rw [p.countP_eq]
    exact ⟨f,hf, by rw [← e,same]; exact yes⟩

end Aligned

namespace Aligned
theorem solve_none_iff {k n : Nat} (v : Fin k → Nat → Bool)
    (target : (Fin k → Bool) → Bool) (quota : Nat → Nat) :
    solve v n target quota = none ↔ ¬ ∃ l : List (Fin n), Arranges v l := by
  rw [solve, Option.map_eq_none_iff, reject_iff]

-- The first judge is the only one supporting both. Two pairs of duplicate ballots.
def shuffled (x : Fin 2) (i : Nat) : Bool :=
  decide (i = 0 ∨ i % 2 = x.val)

#guard solve shuffled 5 (fun w => !(w 0 && w 1)) (· / 2) == some [1,2,3,4]
example : solve shuffled 5 (fun _ => false) (· / 2) = some [] := by decide +kernel
example : recognize (fun x : Fin 3 => fun i => decide (i = x.val)) 3 = none := by decide +kernel
example : recognize shuffled 0 = some [] := by decide +kernel
example : solve (fun _ : Fin 0 => fun _ => true) 3 (fun _ => true) (· / 2) =
    some [0,1,2] := by decide +kernel
end Aligned
