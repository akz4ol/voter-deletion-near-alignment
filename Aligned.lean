import Std

namespace Aligned

-- Zero-based ranks. Only the first m values matter.
def Panel (n m : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i < m → f i < n) ∧ ∀ i j, i < j → j < m → f i < f j

def Ordered (n : Nat) (p : Nat → Bool) : Prop :=
  (∀ i j, i ≤ j → j < n → p j = true → p i = true) ∨
  (∀ i j, i ≤ j → j < n → p i = true → p j = true)

-- t is the largest losing count, e.g. m / 2 for strict majority.
def wins (m t : Nat) (p : Nat → Bool) : Bool :=
  decide (t < (List.range m).countP p)

private theorem splitCount (p : Nat → Bool) {k m : Nat} (h : k ≤ m) :
    (List.range m).countP p =
    (List.range k).countP p +
    ((List.range (m-k)).map (fun x => k+x)).countP p := by
  rw [← List.countP_append, ← List.range_add, Nat.add_sub_of_le h]

theorem pivot {m t : Nat} (ht : t < m) (p : Nat → Bool) :
    ((∀ i j, i ≤ j → j < m → p j = true → p i = true) → wins m t p = p t) ∧
    ((∀ i j, i ≤ j → j < m → p i = true → p j = true) → wins m t p = p (m-1-t)) := by
  constructor
  · intro down
    apply Bool.eq_iff_iff.mpr
    unfold wins
    rw [decide_eq_true_eq]
    constructor
    · intro w
      apply Classical.byContradiction
      intro h
      rw [splitCount p (Nat.le_of_lt ht), (List.countP_eq_zero (l := (List.range (m-t)).map (fun x => t+x)) (p := p)).mpr (by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
        simp at hx
        exact fun y => h (down t _ (by omega) (by omega) y))] at w
      have := List.countP_le_length (p := p) (l := List.range t)
      simp only [List.length_range] at this
      omega
    · intro y
      rw [splitCount p (show t+1 ≤ m by omega), List.countP_eq_length.mpr (by
        intro i hi
        simp at hi
        exact down i t (by omega) ht y), List.length_range]
      omega
  · intro up
    apply Bool.eq_iff_iff.mpr
    unfold wins
    rw [decide_eq_true_eq]
    constructor
    · intro w
      apply Classical.byContradiction
      intro h
      rw [splitCount p (show m-t ≤ m by omega), List.countP_eq_zero.mpr (by
        intro i hi
        simp at hi
        exact fun y => h (up i _ (by omega) (by omega) y))] at w
      have := List.countP_le_length (p := p)
        (l := (List.range (m-(m-t))).map (fun x => m-t+x))
      simp only [List.length_map, List.length_range] at this
      omega
    · intro y
      rw [splitCount p (show m-1-t ≤ m by omega)]
      have allYes : ((List.range (m-(m-1-t))).map (fun x => m-1-t+x)).countP p =
          m-(m-1-t) := by
        rw [List.countP_eq_length.mpr (by
          intro a ha
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
          simp at hx
          exact up _ _ (by omega) (by omega) y), List.length_map, List.length_range]
      omega

variable {n m t : Nat} {f g : Nat → Nat}

theorem Panel.mono (h : Panel n m f) {i j : Nat} (ij : i ≤ j) (hj : j < m) :
    f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le ij with rfl | lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (h.2 i j lt hj)

theorem sameResult (hf : Panel n m f) (hg : Panel n m g) (ht : t < m)
    (left : f t = g t) (right : f (m-1-t) = g (m-1-t))
    (p : Nat → Bool) (hp : Ordered n p) :
    wins m t (p ∘ f) = wins m t (p ∘ g) := by
  rcases hp with down | up
  · have eqn : ∀ u, Panel n m u → wins m t (p ∘ u) = p (u t) :=
      fun u h => (pivot ht _).1 fun _ j ij hj => down _ _ (h.mono ij hj) (h.1 j hj)
    rw [eqn f hf, eqn g hg, left]
  · have eqn : ∀ u, Panel n m u → wins m t (p ∘ u) = p (u (m-1-t)) :=
      fun u h => (pivot ht _).2 fun _ j ij hj => up _ _ (h.mono ij hj) (h.1 j hj)
    rw [eqn f hf, eqn g hg, right]

-- Number of skipped judges before rank i is f i - i.
theorem Panel.gap (h : Panel n m f) {i j : Nat} (ij : i ≤ j) (hj : j < m) :
    f i + (j-i) ≤ f j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            simp
  | succ j ih =>
    by_cases e : i = j+1
    · subst i
      simp
    have := ih (by omega) (by omega)
    have := h.2 j (j+1) (by omega) hj
    omega

theorem Panel.bounds (h : Panel n m f) {i : Nat} (hi : i < m) :
    i ≤ f i ∧ f i - i ≤ n-m := by
  have := h.gap (Nat.zero_le i) hi
  have := h.gap (show i ≤ m-1 by omega) (by omega)
  have := h.1 (m-1) (by omega)
  omega

-- Two jumps in the number of skipped judges suffice, even for coinciding pivots.
def candidate (m t a b i : Nat) : Nat :=
  i + max (if t ≤ i then a else 0) (if m-1-t ≤ i then b else 0)

theorem valid (hm : m ≤ n) {a b : Nat} (ha : a ≤ n-m) (hb : b ≤ n-m) :
    Panel n m (candidate m t a b) := by
  constructor
  · intro i hi
    unfold candidate
    split <;> split <;> omega
  · intro i j ij _
    unfold candidate
    split <;> split <;> split <;> split <;> omega

theorem cover (h : Panel n m f) (ht : t < m) :
    ∃ a ≤ n-m, ∃ b ≤ n-m, ∀ p, Ordered n p →
      wins m t (p ∘ f) = wins m t (p ∘ candidate m t a b) := by
  have hr : m-1-t < m := by omega
  obtain ⟨lo,ha⟩ := h.bounds ht
  obtain ⟨hi,hb⟩ := h.bounds hr
  have hm : m ≤ n := by
    have := h.bounds (show m-1 < m by omega)
    have := h.1 (m-1) (by omega)
    omega
  refine ⟨_, ha, _, hb, sameResult h (valid hm ha hb) ht ?_ ?_⟩
  · simp only [candidate, Nat.le_refl, if_true]
    split
    · rename_i le
      have := h.gap le ht
      omega
    · omega
  · simp only [candidate, Nat.le_refl, if_true]
    split
    · rename_i le
      have := h.gap le hr
      omega
    · omega

variable {Issue : Type}

def outcome (votes : Issue → Nat → Bool) (m t : Nat) (f : Nat → Nat) : Issue → Bool :=
  fun x => wins m t (votes x ∘ f)

-- A target may test any efficiently computable condition on the outcome.
def possible (votes : Issue → Nat → Bool) (target : (Issue → Bool) → Bool)
    (n m t : Nat) : Bool :=
  (List.range (n-m+1)).any fun a =>
    (List.range (n-m+1)).any fun b =>
      target (outcome votes m t (candidate m t a b))

theorem possible_iff {votes : Issue → Nat → Bool} (aligned : ∀ x, Ordered n (votes x))
    (target : (Issue → Bool) → Bool) (hm : m ≤ n) (ht : t < m) :
    possible votes target n m t = true ↔
    ∃ f, Panel n m f ∧ target (outcome votes m t f) = true := by
  simp only [possible, List.any_eq_true, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨a,ha,b,hb,yes⟩
    exact ⟨_,valid hm ha hb,yes⟩
  · rintro ⟨f,h,yes⟩
    obtain ⟨a,ha,b,hb,eqn⟩ := cover h ht
    have e : outcome votes m t f = outcome votes m t (candidate m t a b) :=
      funext fun x => eqn _ (aligned x)
    exact ⟨a,ha,b,hb,e ▸ yes⟩

-- Sorted feasible deletion counts, excluding the empty panel.
def counts (votes : Issue → Nat → Bool) (target : (Issue → Bool) → Bool)
    (n : Nat) (quota : Nat → Nat) : List Nat :=
  (List.range n).filter fun d => possible votes target n (n-d) (quota (n-d))

theorem counts_spec {votes : Issue → Nat → Bool} (aligned : ∀ x, Ordered n (votes x))
    (target : (Issue → Bool) → Bool) (quota : Nat → Nat)
    (ok : ∀ k, 0 < k → quota k < k) (d : Nat) :
    d ∈ counts votes target n quota ↔
    d < n ∧ ∃ f, Panel n (n-d) f ∧
      target (outcome votes (n-d) (quota (n-d)) f) = true := by
  rw [counts, List.mem_filter, List.mem_range]
  by_cases h : d < n
  · rw [possible_iff aligned target (Nat.sub_le n d) (ok _ (by omega))]
  · simp [h]

-- Five judges. Only the central judge votes yes on both premises.
def exampleVotes (x : Bool) (i : Nat) : Bool :=
  if x then decide (i ≤ 2) else decide (2 ≤ i)

theorem exampleAligned : ∀ x, Ordered 5 (exampleVotes x) := by
  intro x
  cases x
  · right
    simp [exampleVotes]
    omega
  · left
    simp [exampleVotes]
    omega

theorem exampleCounts : counts exampleVotes (fun v => !(v true && v false)) 5 (· / 2) =
    [1,2,3,4] := by decide

end Aligned

namespace Aligned

theorem exampleMinimum (d : Nat) :
    (d < 5 ∧ ∃ f, Panel 5 (5-d) f ∧
      (!(outcome exampleVotes (5-d) ((5-d)/2) f true &&
         outcome exampleVotes (5-d) ((5-d)/2) f false)) = true) ↔
    1 ≤ d ∧ d ≤ 4 := by
  have spec := counts_spec exampleAligned (fun v => !(v true && v false))
    (· / 2) (by intro k hk; omega) d
  rw [exampleCounts] at spec
  simp only [List.mem_cons, List.not_mem_nil, or_false] at spec
  exact spec.symm.trans (by omega)

end Aligned
