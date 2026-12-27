import Recognition

namespace Aligned.Almost

-- n original core judges, m retained. Each requested rank adds one jump
-- to the nondecreasing number of skipped judges. Extra ranks are harmless.
def raiseAt (r a : Nat) (f : Nat → Nat) (i : Nat) :=
  if r ≤ i then max (f i) (i+a) else f i

def samples (d : Nat) : List Nat → List (Nat → Nat)
  | [] => [id]
  | r :: rs => (samples d rs).flatMap fun f =>
      (List.range (d+1)).map fun a => raiseAt r a f

variable {n m t : Nat} {f g : Nat → Nat} {rs : List Nat}

theorem sample_length (d : Nat) (ranks : List Nat) :
    (samples d ranks).length = (d+1)^ranks.length := by
  induction ranks with
  | nil => simp [samples]
  | cons r rs ih =>
    rw [samples, List.length_flatMap, List.length_cons, Nat.pow_succ, ← ih]
    generalize samples d rs = l
    induction l with
    | nil => simp
    | cons a l hl => simp only [List.length_map, List.length_range] at hl; simp [hl, Nat.add_mul, Nat.add_comm]

theorem legal (hm : m ≤ n) (h : g ∈ samples (n-m) rs) : Panel n m g := by
  induction rs generalizing g with
  | nil =>
    simp [samples] at h
    subst g
    exact ⟨fun i hi => by simp; omega, fun _ _ ij _ => ij⟩
  | cons r rs ih =>
    simp only [samples, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨u,hu,a,ha,rfl⟩ := h
    have p := ih hu
    constructor
    · intro i hi
      have := p.1 i hi
      unfold raiseAt
      split <;> omega
    · intro i j ij hj
      have := p.2 i j ij hj
      unfold raiseAt
      split <;> split <;> omega

theorem matchesRanks (h : Panel n m f) (ranks : List Nat) :
    ∃ u ∈ samples (n-m) ranks, (∀ i, i < m → u i ≤ f i) ∧
      ∀ i ∈ ranks, i < m → u i = f i := by
  induction ranks with
  | nil =>
    exact ⟨id, by simp [samples], fun i hi => (h.bounds hi).1, by simp⟩
  | cons r rs ih =>
    obtain ⟨u,hu,low,eq⟩ := ih
    let a := if r < m then f r - r else 0
    have bound : a ≤ n-m := by
      unfold a
      split
      · exact (h.bounds ‹_›).2
      · omega
    have lower : ∀ i, i < m → raiseAt r a u i ≤ f i := by
      intro i hi
      have := low i hi
      unfold raiseAt
      split
      · rename_i le
        have gap := h.gap le hi
        have b := (h.bounds (show r < m by omega)).1
        unfold a
        split <;> omega
      · assumption
    refine ⟨raiseAt r a u, ?_, lower, ?_⟩
    · rw [samples, List.mem_flatMap]
      exact ⟨u,hu,List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),rfl⟩⟩
    · intro i mem hi
      apply Nat.le_antisymm (lower i hi)
      rcases List.mem_cons.mp mem with e | tail
      · subst i
        simp only [raiseAt, Nat.le_refl, if_true, a, hi]
        omega
      · have := eq i tail hi
        unfold raiseAt
        split <;> omega

-- e retained exceptions contribute between 0 and e yes votes per issue.
def ranks (m t e : Nat) := (List.range (e+1)).flatMap fun c => [t-c, m-1-(t-c)]

def combined (m t c : Nat) (p : Nat → Bool) :=
  decide (t < c + (List.range m).countP p)

theorem shifted {c e : Nat} (hc : c ≤ e) (hf : Panel n m f) (hg : Panel n m g)
    (eq : ∀ i ∈ ranks m t e, i < m → g i = f i)
    (p : Nat → Bool) (hp : Ordered n p) :
    combined m t c (p ∘ f) = combined m t c (p ∘ g) := by
  have upper (u : Nat → Nat) : (List.range m).countP (p ∘ u) ≤ m := by
    simpa using (List.countP_le_length (p := p ∘ u) (l := List.range m))
  unfold combined
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  by_cases active : t-c < m
  · have both : ∀ i ∈ [t-c, m-1-(t-c)], g i = f i := by
      intro i hi
      apply eq i (List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (by omega),hi⟩)
      simp at hi
      omega
    have same := sameResult hg hf active (both _ (by simp)) (both _ (by simp)) p hp
    have iff := Bool.eq_iff_iff.mp same
    simp only [wins, decide_eq_true_eq] at iff
    omega
  · have := upper f
    have := upper g
    omega

end Aligned.Almost

namespace Aligned.Almost

variable {α : Type} {n m t : Nat}

theorem rank_length (m t e : Nat) : (ranks m t e).length = 2*(e+1) := by
  unfold ranks
  rw [List.length_flatMap]
  conv => rhs; arg 2; rw [← List.length_range (n := e+1)]
  generalize List.range (e+1) = l
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.mul_add] at ih ⊢; omega

-- Positions in the exception list are distinct even when ballots coincide.
def choices : List α → List (List α)
  | [] => [[]]
  | x :: xs => let l := choices xs; l ++ l.map (x :: ·)

theorem choices_spec {s xs : List α} : s ∈ choices xs ↔ s.Sublist xs := by
  constructor
  · induction xs generalizing s with
    | nil => simp [choices]
    | cons x xs ih =>
      rw [choices, List.mem_append, List.mem_map]
      rintro (h | ⟨u,hu,rfl⟩)
      · exact (ih h).cons x
      · exact (ih hu).cons_cons x
  · intro h
    induction h with
    | slnil => simp [choices]
    | cons x _ ih => exact List.mem_append_left _ ih
    | cons_cons x _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

variable (core : α → Nat → Bool) (target : (α → Bool) → Bool)

def result (m t : Nat) (kept : List (α → Bool)) (f : Nat → Nat) (x : α) :=
  combined m t (kept.countP (fun ballot => ballot x)) (core x ∘ f)

def fixed (n m t : Nat) (kept : List (α → Bool)) :=
  (samples (n-m) (ranks m t kept.length)).any fun f => target (result core m t kept f)

theorem fixed_iff (aligned : ∀ x, Ordered n (core x)) (hm : m ≤ n)
    (kept : List (α → Bool)) :
    fixed core target n m t kept = true ↔
    ∃ f, Panel n m f ∧ target (result core m t kept f) = true := by
  rw [fixed, List.any_eq_true]
  constructor
  · rintro ⟨g,hg,yes⟩
    exact ⟨g,legal hm hg,yes⟩
  · rintro ⟨f,hf,yes⟩
    obtain ⟨g,hg,_,eq⟩ := matchesRanks hf (ranks m t kept.length)
    have same : result core m t kept f = result core m t kept g := by
      funext x
      exact shifted (List.countP_le_length (p := fun b : α → Bool => b x) (l := kept))
        hf (legal hm hg) eq _ (aligned x)
    exact ⟨g,hg, by rw [← same]; exact yes⟩

-- Quota uses the size of the entire remaining panel. A zero-sized core
-- is permitted, but the entire panel must be nonempty.
def feasible (n size t : Nat) (exceptions : List (α → Bool)) :=
  (choices exceptions).any fun kept =>
    decide (kept.length ≤ size ∧ size - kept.length ≤ n) &&
    fixed core target n (size-kept.length) t kept

def deletionCounts (n : Nat) (exceptions : List (α → Bool)) (quota : Nat → Nat) :=
  let total := n + exceptions.length
  (List.range total).filter fun d =>
    feasible core target n (total-d) (quota (total-d)) exceptions

theorem counts_iff (aligned : ∀ x, Ordered n (core x))
    (exceptions : List (α → Bool)) (quota : Nat → Nat) (d : Nat) :
    d ∈ deletionCounts core target n exceptions quota ↔
    d < n + exceptions.length ∧
    ∃ kept, kept.Sublist exceptions ∧ ∃ m, m + kept.length + d = n + exceptions.length ∧
      ∃ f, Panel n m f ∧ target (result core m (quota (m+kept.length)) kept f) = true := by
  simp only [deletionCounts, List.mem_filter, List.mem_range, feasible, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, choices_spec]
  apply and_congr_right
  intro hd
  constructor
  · rintro ⟨kept,hk,⟨small,hm⟩,yes⟩
    refine ⟨kept,hk,n + exceptions.length - d - kept.length,?_,?_⟩
    · omega
    · rw [Nat.sub_add_cancel small]
      exact (fixed_iff core target aligned hm kept).mp yes
  · rintro ⟨kept,hk,m,size,f,hf,yes⟩
    have bound : m ≤ n := by
      by_cases z : m = 0
      · omega
      have := hf.1 (m-1) (by omega)
      have := hf.bounds (show m-1 < m by omega)
      omega
    refine ⟨kept,hk,⟨by omega,by omega⟩,?_⟩
    rw [show n + exceptions.length - d = m + kept.length by omega, Nat.add_sub_cancel]
    exact (fixed_iff core target aligned bound kept).mpr ⟨f,hf,yes⟩

end Aligned.Almost

namespace Aligned.Almost

-- Enumerate only splits with at most b exceptions, trying the intact core first.
def splits : Nat → List Nat → List (List Nat × List Nat)
  | _, [] => [([],[])]
  | 0, i :: ids => [(i :: ids, [])]
  | b+1, i :: ids =>
    ((splits (b+1) ids).map fun p => (i :: p.1, p.2)) ++
    ((splits b ids).map fun p => (p.1, i :: p.2))

theorem split_ok {b : Nat} {ids c e : List Nat} (h : (c,e) ∈ splits b ids) :
    (c ++ e).Perm ids ∧ e.length ≤ b := by
  induction ids generalizing b c e with
  | nil => simp [splits] at h; obtain ⟨rfl,rfl⟩ := h; simp
  | cons i ids ih =>
    cases b with
    | zero => simp [splits] at h; obtain ⟨rfl,rfl⟩ := h; simp
    | succ b =>
      simp only [splits,List.mem_append,List.mem_map] at h
      rcases h with ⟨⟨u,w⟩,mem,pair⟩ | ⟨⟨u,w⟩,mem,pair⟩
      all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      · exact ⟨(ih mem).1.cons i, (ih mem).2⟩
      · exact ⟨List.perm_middle.trans ((ih mem).1.cons i), Nat.succ_le_succ (ih mem).2⟩

theorem split_complete {b : Nat} {ids c : List Nat} (h : c.Sublist ids)
    (bound : ids.length ≤ c.length+b) : ∃ e, (c,e) ∈ splits b ids := by
  induction h generalizing b with
  | slnil => exact ⟨[], by simp [splits]⟩
  | @cons c ids i h ih =>
    have := h.length_le
    simp only [List.length_cons] at bound
    cases b with
    | zero => omega
    | succ b =>
      obtain ⟨e,he⟩ := ih (b := b) (by omega)
      exact ⟨i :: e,List.mem_append_right _ (List.mem_map.mpr ⟨(c,e),he,rfl⟩)⟩
  | @cons_cons c ids i h ih =>
    simp only [List.length_cons] at bound
    cases b with
    | zero =>
      have same := h.eq_of_length (by have := h.length_le; omega)
      subst c
      exact ⟨[], by simp [splits]⟩
    | succ b =>
      obtain ⟨e,he⟩ := ih (b := b+1) (by omega)
      exact ⟨e,List.mem_append_left _ (List.mem_map.mpr ⟨(c,e),he,rfl⟩)⟩

variable {k : Nat} (v : Fin k → Nat → Bool)

def restrictTo (c : List Nat) (x : Fin k) (i : Nat) := v x (c.getD i 0)

def attempt (p : List Nat × List Nat) :=
  (recognize (restrictTo v p.1) p.1.length).map fun l =>
    (l.map (fun i => p.1[i.val]), p.2)

def discover (n b : Nat) := (splits b (List.range n)).findSome? (attempt v)

theorem attempt_ok {n b : Nat} {c e u w : List Nat} (perm : (u ++ w).Perm (List.range n))
    (bound : w.length ≤ b) (yes : attempt v (u,w) = some (c,e)) :
    (c ++ e).Perm (List.range n) ∧ e.length ≤ b ∧ ∀ x, Ordered c.length (restrictTo v c x) := by
  obtain ⟨l,hl,pair⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  simp only at hl ⊢
  obtain ⟨lp,ord⟩ := sound _ hl
  have len : l.length = u.length := by simpa using lp.length_eq
  have same : (List.finRange u.length).map (fun i => u[i.val]) = u := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  have reordered := lp.map (fun i => u[i.val])
  rw [same] at reordered
  refine ⟨(reordered.append_right w).trans perm,bound,?_⟩
  intro x
  simp only [List.length_map,len]
  have value (i : Nat) (hi : i < u.length) :
      restrictTo v (l.map (fun j => u[j.val])) x i =
        (restrictTo v u x ∘ idAt l) i := by
    have li : i < l.length := by omega
    simp [restrictTo, idAt, List.getD, li]
  rcases ord x with down | up
  · left
    intro i j ij hj
    rw [value i (by omega), value j hj]
    exact down i j ij hj
  · right
    intro i j ij hj
    rw [value i (by omega), value j hj]
    exact up i j ij hj

theorem discover_ok {n b : Nat} {c e : List Nat} (h : discover v n b = some (c,e)) :
    (c ++ e).Perm (List.range n) ∧ e.length ≤ b ∧ ∀ x, Ordered c.length (restrictTo v c x) := by
  obtain ⟨pre,⟨u,w⟩,post,eqn,yes,_⟩ := List.findSome?_eq_some_iff.mp h
  have mem : (u,w) ∈ splits b (List.range n) := by rw [eqn]; simp
  obtain ⟨perm,bound⟩ := split_ok mem
  exact attempt_ok v perm bound yes

theorem discover_complete {n b : Nat} {c : List Nat} (sub : c.Sublist (List.range n))
    (budget : n ≤ c.length+b) (ok : ∃ l : List (Fin c.length), Arranges (restrictTo v c) l) :
    discover v n b ≠ none := by
  obtain ⟨e,he⟩ := split_complete sub (b := b) (by simpa using budget)
  intro bad
  have no := List.findSome?_eq_none_iff.mp bad (c,e) he
  exact (reject_iff _).mp (Option.map_eq_none_iff.mp no) ok

def run (n b : Nat) (target : (Fin k → Bool) → Bool) (quota : Nat → Nat) :=
  (discover v n b).map fun (c,e) =>
    deletionCounts (restrictTo v c) target c.length (e.map fun i x => v x i) quota

end Aligned.Almost

namespace Aligned.Almost

variable {k m : Nat} (v : Fin k → Nat → Bool)

def direct (s : List Nat) (t : Nat) (x : Fin k) :=
  decide (t < s.countP (v x))

theorem select_iff {c s : List Nat} (len : s.length = m) :
    s.Sublist c ↔ ∃ f, Panel c.length m f ∧ s = (List.range m).map (fun i => c.getD (f i) 0) := by
  constructor
  · intro h
    obtain ⟨r,rfl,pw⟩ := List.sublist_eq_map_getElem h
    simp only [List.length_map] at len
    let f := fun i => if hi : i < r.length then r[i].val else 0
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro i hi
      have b : i < r.length := by omega
      simp only [f, dif_pos b]
      exact r[i].isLt
    · intro i j ij hj
      have b : i < r.length := by omega
      have a : j < r.length := by omega
      simp only [f, dif_pos b, dif_pos a]
      exact List.pairwise_iff_getElem.mp pw i j b a ij
    · apply List.ext_getElem (by simp [len])
      intro i hi hj
      simp only [List.length_map] at hi
      simp [f, hi, List.getD]
  · rintro ⟨f,h,rfl⟩
    let r := List.ofFn (fun i : Fin m => (⟨f i.val, h.1 _ i.isLt⟩ : Fin c.length))
    have pw : r.Pairwise (· < ·) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ij
      simp only [r, List.getElem_ofFn, Fin.mk_lt_mk]
      exact h.2 i j ij (by simpa [r] using hj)
    have e : (List.range m).map (fun i => c.getD (f i) 0) = r.map (fun i => c[i.val]) := by
      apply List.ext_getElem (by simp [r])
      intro i hi hj
      have bound := h.1 i (by simpa using hi)
      simp [List.getD, r, List.getElem?_eq_getElem bound]
    rw [e]
    exact List.map_getElem_sublist pw

private theorem transfer {s c w u : List Nat} {f : Nat → Nat} (t : Nat)
    (hs : s = (List.range m).map (fun i => c.getD (f i) 0)) (p : u.Perm (s ++ w)) :
    direct v u t = result (restrictTo v c) m t (w.map fun i x => v x i) f := by
  funext x
  unfold direct result combined
  rw [p.countP_eq, List.countP_append, hs, List.countP_map, List.countP_map, Nat.add_comm]
  rfl

theorem split_counts_iff {n : Nat} {target : (Fin k → Bool) → Bool} {quota : Nat → Nat}
    {c e : List Nat} (perm : (c ++ e).Perm (List.range n))
    (ord : ∀ x, Ordered c.length (restrictTo v c x)) (d : Nat) :
    d ∈ deletionCounts (restrictTo v c) target c.length (e.map fun i x => v x i) quota ↔
    d < n ∧ ∃ u, u.Sublist (List.range n) ∧ u.length + d = n ∧
      target (direct v u (quota u.length)) = true := by
  have size := perm.length_eq
  simp only [List.length_append,List.length_range] at size
  rw [counts_iff _ _ ord]
  simp only [List.length_map,size]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨kept,hk,m,hm,f,hf,yes⟩
    obtain ⟨w,hw,rfl⟩ := List.sublist_map_iff.mp hk
    let s := (List.range m).map (fun i => c.getD (f i) 0)
    have ls : s.length = m := by simp [s]
    have hs : s.Sublist c := (select_iff ls).mpr ⟨f,hf,rfl⟩
    obtain ⟨u,p,sub⟩ := List.exists_perm_sublist (hs.append hw) perm
    have len := p.length_eq
    rw [List.length_append,ls] at len
    simp only [List.length_map] at hm yes
    refine ⟨u,sub,by omega,?_⟩
    rw [transfer v _ (m := m) (c := c) (f := f) rfl p,len]
    exact yes
  · rintro ⟨u,sub,len,yes⟩
    obtain ⟨z,p,hz⟩ := List.exists_perm_sublist sub perm.symm
    obtain ⟨s,w,rfl,hs,hw⟩ := List.sublist_append_iff.mp hz
    obtain ⟨f,hf,eq⟩ := (select_iff rfl).mp hs
    have sz := p.symm.length_eq
    rw [List.length_append] at sz
    refine ⟨_,hw.map (fun i x => v x i),s.length,by simp only [List.length_map]; omega,f,hf,?_⟩
    rw [transfer v _ eq p.symm,sz] at yes
    simpa only [List.length_map] using yes

theorem run_iff {n b : Nat} {target : (Fin k → Bool) → Bool} {quota : Nat → Nat}
    {ds : List Nat} (h : run v n b target quota = some ds) (d : Nat) :
    d ∈ ds ↔ d < n ∧ ∃ u, u.Sublist (List.range n) ∧ u.length + d = n ∧
      target (direct v u (quota u.length)) = true := by
  obtain ⟨⟨c,e⟩,found,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨perm,_,ord⟩ := discover_ok v found
  exact split_counts_iff v perm ord d

def triangle (x : Fin 3) (i : Nat) := decide (x.val = i)
#guard run triangle 3 0 (fun w => w 2) (· / 2) == none
#guard run triangle 3 1 (fun w => w 2) (· / 2) == some [2]
#guard run triangle 3 1 (fun w => w 0) (· / 2) == some [2]
#guard run triangle 3 1 (fun w => !(w 0 || w 1 || w 2)) (· / 2) == some [0,1]
#guard run triangle 3 1 (fun w => w 0 && w 1 && w 2) (fun _ => 0) == some [0]
#guard run triangle 0 0 (fun _ => true) (· / 2) == some []
#guard run (fun x : Fin 2 => shuffled x) 5 0 (fun w => !(w 0 && w 1)) (· / 2) == some [1,2,3,4]

end Aligned.Almost

namespace Aligned.Almost

private theorem core_sublist {b : Nat} {ids c e : List Nat} (h : (c,e) ∈ splits b ids) :
    c.Sublist ids := by
  induction ids generalizing b c e with
  | nil => simp [splits] at h; simp [h.1]
  | cons i ids ih =>
    cases b with
    | zero => simp [splits] at h; simp [h.1]
    | succ b =>
      simp only [splits,List.mem_append,List.mem_map] at h
      rcases h with ⟨⟨u,w⟩,mem,pair⟩ | ⟨⟨u,w⟩,mem,pair⟩
      all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      · exact (ih mem).cons_cons i
      · exact (ih mem).cons i

theorem run_none_iff {k n b : Nat} (v : Fin k → Nat → Bool)
    (target : (Fin k → Bool) → Bool) (quota : Nat → Nat) :
    run v n b target quota = none ↔
    ¬ ∃ c, c.Sublist (List.range n) ∧ n ≤ c.length + b ∧
      ∃ l : List (Fin c.length), Arranges (restrictTo v c) l := by
  rw [run,Option.map_eq_none_iff]
  constructor
  · rintro bad ⟨c,sub,budget,ok⟩
    exact discover_complete v sub budget ok bad
  · intro bad
    apply List.findSome?_eq_none_iff.mpr
    rintro ⟨c,e⟩ mem
    obtain ⟨p,bound⟩ := split_ok mem
    have len := p.length_eq
    simp only [List.length_append,List.length_range] at len
    apply Option.map_eq_none_iff.mpr
    apply (reject_iff _).mpr
    exact fun ok => bad ⟨c,core_sublist mem,by omega,ok⟩

-- For k core survivors plus k+1 exceptions, strict majority can read
-- the original ID of every surviving core rank by prefix comparisons.
theorem read_rank {n k i : Nat} {f : Nat → Nat} (hf : Panel n k f)
    (hi : i < k) (j : Nat) :
    combined k k (k-i) (fun a => decide (f a ≤ j)) = decide (f i ≤ j) := by
  let p := fun a => decide (f a ≤ j)
  have down : ∀ a b, a ≤ b → b < k → p b = true → p a = true := by
    intro a b ab hb
    have := hf.mono ab hb
    simp only [p,decide_eq_true_eq]
    omega
  have same := Bool.eq_iff_iff.mp ((pivot hi p).1 down)
  change combined k k (k-i) p = p i
  apply Bool.eq_iff_iff.mpr
  simp only [combined,wins,decide_eq_true_eq] at same ⊢
  rw [← same]
  omega

end Aligned.Almost
