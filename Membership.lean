import Width
import ThreeCNF

namespace Aligned.Almost.Membership
open Clique

-- One position per possible exceptional yes count and direction.
abbrev Slot (b : Nat) := Fin (b+1) × Bool
def slots (b : Nat) := cross (List.finRange (b+1)) [false,true]
theorem in_slots {b : Nat} (i : Slot b) : i ∈ slots b := by
  rcases i with ⟨i,_|_⟩ <;> simp [slots,cross_mem]

variable {b n m t : Nat}

def rank (m t : Nat) (s : Slot b) :=
  if s.2 then t-s.1.val else m-1-(t-s.1.val)

-- Every slot, even an unused one, gets a skip value between 0 and n-m.
def Fits (m t : Nat) (x : Slot b → Nat) : Prop :=
  ∀ i j, rank m t i ≤ rank m t j → x i ≤ x j

def fill (m t : Nat) (x : Slot b → Nat) : List (Slot b) → Nat → Nat
  | [], _ => 0
  | s :: ss, a => max (if rank m t s ≤ a then x s else 0) (fill m t x ss a)

theorem fill_le {x : Slot b → Nat} (ss : List (Slot b)) (a z : Nat)
    (h : ∀ i, rank m t i ≤ a → x i ≤ z) : fill m t x ss a ≤ z := by
  induction ss with
  | nil => simp [fill]
  | cons s ss ih =>
    rw [fill]
    split
    · have := h s ‹_›; omega
    · omega

theorem fill_ge {x : Slot b → Nat} {i : Slot b} {a : Nat}
    {ss : List (Slot b)} (mem : i ∈ ss) (le : rank m t i ≤ a) :
    x i ≤ fill m t x ss a := by
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    rw [fill]
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [if_pos le]; omega
    · have := ih tail; omega

theorem fill_mono (x : Slot b → Nat) (ss : List (Slot b)) {a d : Nat} (ad : a ≤ d) :
    fill m t x ss a ≤ fill m t x ss d := by
  induction ss with
  | nil => simp [fill]
  | cons s ss ih => rw [fill,fill]; split <;> split <;> omega

def selection (m t : Nat) (x : Slot b → Nat) (a : Nat) := a + fill m t x (slots b) a

theorem realize (hm : m ≤ n) {x : Slot b → Nat} (hx : ∀ i, x i ≤ n-m)
    (fit : Fits m t x) :
    Panel n m (selection m t x) ∧
    ∀ i, selection m t x (rank m t i) = rank m t i + x i := by
  unfold selection
  constructor
  · constructor
    · intro i hi
      have := fill_le (m := m) (t := t) (x := x) (slots b) i (n-m) (fun s _ => hx s)
      dsimp only; omega
    · intro i j ij _
      have := fill_mono (m := m) (t := t) x (slots b) (Nat.le_of_lt ij)
      dsimp only; omega
  · intro i
    have := fill_le (m := m) (t := t) (x := x) (slots b) (rank m t i) (x i)
      (fun s => fit s i)
    have := fill_ge (x := x) (m := m) (t := t) (in_slots i) (Nat.le_refl _)
    omega

theorem extract {f : Nat → Nat} (hf : Panel n m f) (t b : Nat) :
    ∃ x : Slot b → Nat, (∀ i, x i ≤ n-m) ∧ Fits m t x ∧
      ∀ i, rank m t i < m → f (rank m t i) = rank m t i + x i := by
  let gap := fun r => if r < m then f r - r else n-m
  have bound (r : Nat) : gap r ≤ n-m := by
    unfold gap
    split
    · exact (hf.bounds ‹_›).2
    · omega
  refine ⟨fun i => gap (rank m t i),fun i => bound _,?_,?_⟩
  · intro i j le
    by_cases h : rank m t j < m
    · have := hf.gap le h
      have := (hf.bounds (show rank m t i < m by omega)).1
      simp only [gap,if_pos h,if_pos (show rank m t i < m by omega)]
      omega
    · exact Nat.le_trans (bound _) (by simp [gap,h])
  · intro i hi
    have := (hf.bounds hi).1
    simp only [gap,if_pos hi]
    omega

variable {α : Type}
abbrev Formula (α : Type) := List ((α × Bool) × (α × Bool) × (α × Bool))
def accepts (q : Formula α) (w : α → Bool) := q.all fun p =>
  (w p.1.1 == p.1.2) || (w p.2.1.1 == p.2.1.2) || (w p.2.2.1 == p.2.2.2)

def slot (b c : Nat) (p : Nat → Bool) : Slot b :=
  (⟨min c b, by omega⟩,p 0)

-- Evaluate a single issue from one skip count, using the threshold translation.
def bit (n m t c : Nat) (p : Nat → Bool) (z : Nat) :=
  Two.read (fun i a => decide (i+z < a)) (Two.translate n m t c p)

theorem bit_ok {f : Nat → Nat} (hf : Panel n m f) (p : Nat → Bool) (hp : Ordered n p)
    {c z : Nat} (hc : c ≤ b)
    (h : rank m t (slot b c p) < m →
      f (rank m t (slot b c p)) = rank m t (slot b c p) + z) :
    bit n m t c p z = combined m t c (p ∘ f) := by
  rw [← Two.translate_ok (w := fun i a => decide (f i < a)) hf
    (fun _ _ _ _ => by simp) p hp c]
  unfold bit Two.translate
  simp only [rank,slot,Nat.min_eq_left hc] at h
  split
  · rfl
  split
  · rfl
  split
  · rename_i e
    simp only [if_pos e] at h
    simp only [Two.yes,Two.read,h (by omega)]
  · rename_i e
    simp only [if_neg e] at h
    simp only [Two.no,Two.read,h (by omega)]

-- One scenario fixes the core size, the quota and the retained exceptional ballots.
structure Scenario (α : Type) where
  m : Nat
  t : Nat
  kept : List (α → Bool)

abbrev Triple (α : Type) := α × α × α
def cube {A : Type} (l : List A) := cross l (cross l l)
theorem cube_mem {A : Type} (l : List A) (p : Triple A) :
    p ∈ cube l ↔ p.1 ∈ l ∧ p.2.1 ∈ l ∧ p.2.2 ∈ l := by
  simp only [cube,cross_mem]

variable (core : α → Nat → Bool) (q : Formula α)
def useSlot (b : Nat) (s : Scenario α) (a : α) :=
  slot b (s.kept.countP fun v => v a) (core a)
def literal (n : Nat) (s : Scenario α) (l : α × Bool) (z : Nat) :=
  bit n s.m s.t (s.kept.countP fun v => v l.1) (core l.1) z == l.2
def scope (b : Nat) (s : Scenario α) (p : Triple (α × Bool)) :=
  (useSlot core b s p.1.1, useSlot core b s p.2.1.1, useSlot core b s p.2.2.1)

def localTest (n : Nat) (s : Scenario α) (r : Triple (Slot b)) (z : Triple Nat) :=
  decide (rank s.m s.t r.1 ≤ rank s.m s.t r.2.1 → z.1 ≤ z.2.1) &&
    q.all fun p => if scope core b s p = r then
      literal core n s p.1 z.1 || literal core n s p.2.1 z.2.1 || literal core n s p.2.2 z.2.2
      else true

def pick {A : Type} (x : A → Nat) (r : Triple A) := (x r.1,x r.2.1,x r.2.2)
def predicted (n : Nat) (s : Scenario α) (x : Slot b → Nat) (a : α) :=
  bit n s.m s.t (s.kept.countP fun v => v a) (core a) (x (useSlot core b s a))

theorem local_iff (n : Nat) (s : Scenario α) (x : Slot b → Nat) :
    (∀ r, localTest core q n s r (pick x r) = true) ↔
      Fits s.m s.t x ∧ accepts q (predicted core n s x) = true := by
  simp only [localTest,pick,Bool.and_eq_true,List.all_eq_true,accepts]
  constructor
  · intro h
    refine ⟨fun i j => of_decide_eq_true (h (i,j,i)).1,?_⟩
    intro p hp
    have y := (h (scope core b s p)).2 p hp
    rw [if_pos rfl] at y
    exact y
  · rintro ⟨fit,yes⟩ r
    refine ⟨decide_eq_true (fit _ _),?_⟩
    intro p hp
    split
    · rename_i e
      subst r
      exact yes p hp
    · rfl

theorem predicted_ok (aligned : ∀ a, Ordered n (core a)) (s : Scenario α)
    (he : s.kept.length ≤ b) (x : Slot b → Nat) {f : Nat → Nat}
    (hf : Panel n s.m f)
    (eq : ∀ i, rank s.m s.t i < s.m → f (rank s.m s.t i) = rank s.m s.t i + x i) :
    predicted core n s x = result core s.m s.t s.kept f := by
  funext a
  exact bit_ok hf _ (aligned a) (Nat.le_trans List.countP_le_length he) (eq _)

theorem scenario_iff (aligned : ∀ a, Ordered n (core a)) (s : Scenario α)
    (hm : s.m ≤ n) (he : s.kept.length ≤ b) :
    (∃ x : Slot b → Nat, (∀ i, x i ≤ n-s.m) ∧
        ∀ r, localTest core q n s r (pick x r) = true) ↔
      ∃ f, Panel n s.m f ∧ accepts q (result core s.m s.t s.kept f) = true := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨fit,yes⟩ := (local_iff core q n s x).mp h
    obtain ⟨hf,eq⟩ := realize hm hx fit
    rw [predicted_ok core aligned s he x hf (fun i _ => eq i)] at yes
    exact ⟨_,hf,yes⟩
  · rintro ⟨f,hf,yes⟩
    obtain ⟨x,hx,fit,eq⟩ := extract hf s.t b
    exact ⟨x,hx,(local_iff core q n s x).mpr
      ⟨fit,by rw [predicted_ok core aligned s he x hf eq]; exact yes⟩⟩

-- A multipartite graph with two families of colors. Each part lists its
-- vertices. Distinct parts in one family are completely joined. Across
-- families an edge requires the same scenario and agreement at shared slots.
abbrev Single := Nat × Nat
abbrev Joint := Nat × Triple Nat
structure Graph (b : Nat) where
  left : Slot b → List Single
  right : Triple (Slot b) → List Joint

def adjacent (i : Slot b) (u : Single) (r : Triple (Slot b)) (v : Joint) : Bool :=
  decide (u.1 = v.1 ∧ (i = r.1 → u.2 = v.2.1) ∧
    (i = r.2.1 → u.2 = v.2.2.1) ∧ (i = r.2.2 → u.2 = v.2.2.2))

def Colorful (g : Graph b) : Prop :=
  ∃ (u : Slot b → Single) (v : Triple (Slot b) → Joint),
    (∀ i, u i ∈ g.left i) ∧ (∀ r, v r ∈ g.right r) ∧
      ∀ i r, adjacent i (u i) r (v r) = true

def graph (n b : Nat) (ss : List (Scenario α)) : Graph b where
  left _ := (List.finRange ss.length).flatMap fun j =>
    (List.range (n-ss[j.val].m+1)).map fun z => (j.val,z)
  right r := (List.finRange ss.length).flatMap fun j =>
    ((cube (List.range (n-ss[j.val].m+1))).filter (localTest core q n ss[j.val] r)).map
      fun z => (j.val,z)

theorem graph_iff (n b : Nat) (ss : List (Scenario α)) :
    Colorful (graph core q n b ss) ↔
    ∃ s ∈ ss, ∃ x : Slot b → Nat, (∀ i, x i ≤ n-s.m) ∧
        ∀ r, localTest core q n s r (pick x r) = true := by
  constructor
  · rintro ⟨u,v,L,R,A⟩
    simp only [adjacent,decide_eq_true_eq] at A
    let o : Slot b := (⟨0,by omega⟩,false)
    obtain ⟨j,_,mo⟩ := List.mem_flatMap.mp (L o)
    obtain ⟨z,_,e⟩ := List.mem_map.mp mo
    have tag (r) : (v r).1 = j.val := (A o r).1.symm.trans (congrArg Prod.fst e.symm)
    let x := fun i => (u i).2
    refine ⟨ss[j.val],List.getElem_mem _,x,?_,?_⟩
    · intro i
      obtain ⟨l,_,mem⟩ := List.mem_flatMap.mp (L i)
      obtain ⟨y,hy,ey⟩ := List.mem_map.mp mem
      have E : l = j := Fin.ext ((congrArg Prod.fst ey).trans
        ((A i (o,o,o)).1.trans (tag _)))
      subst l
      unfold x
      rw [← ey]
      exact Nat.le_of_lt_succ (List.mem_range.mp hy)
    · intro r
      obtain ⟨l,_,mem⟩ := List.mem_flatMap.mp (R r)
      obtain ⟨y,hy,ey⟩ := List.mem_map.mp mem
      have E : l = j := Fin.ext ((congrArg Prod.fst ey).trans (tag r))
      subst l
      have picked : pick x r = y := by
        have a := (A r.1 r).2.1 rfl
        have c := (A r.2.1 r).2.2.1 rfl
        have d := (A r.2.2 r).2.2.2 rfl
        rw [← ey] at a c d
        exact Prod.ext a (Prod.ext c d)
      rw [picked]
      exact (List.mem_filter.mp hy).2
  · rintro ⟨s,hs,x,bound,good⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hs
    let j : Fin ss.length := ⟨a,ha⟩
    refine ⟨fun i => (a,x i),fun r => (a,pick x r),?_,?_,?_⟩
    · intro i
      exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr
        ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (bound i)),rfl⟩⟩
    · intro r
      refine List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr
        ⟨pick x r,List.mem_filter.mpr ⟨?_,good r⟩,rfl⟩⟩
      rw [cube_mem]
      exact ⟨List.mem_range.mpr (Nat.lt_succ_of_le (bound _)),
        List.mem_range.mpr (Nat.lt_succ_of_le (bound _)),
        List.mem_range.mpr (Nat.lt_succ_of_le (bound _))⟩
    · intro i r
      simp only [adjacent,decide_eq_true_eq,pick]
      exact ⟨True.intro,fun e => congrArg x e,fun e => congrArg x e,fun e => congrArg x e⟩

-- Group all acceptable deletion counts and exception choices in a single graph.
def casesFor (n : Nat) (e : List (α → Bool)) (allow : Nat → Bool) (quota : Nat → Nat) :=
  let total := n+e.length
  ((List.range total).filter allow).flatMap fun d =>
    let size := total-d
    ((choices e).filter (fun u => decide (u.length ≤ size ∧ size-u.length ≤ n))).map
      fun u => (⟨size-u.length,quota size,u⟩ : Scenario α)

theorem split_iff (aligned : ∀ a, Ordered n (core a)) {e : List (α → Bool)}
    (bound : e.length ≤ b) (allow : Nat → Bool) (quota : Nat → Nat) :
    Colorful (graph core q n b (casesFor n e allow quota)) ↔
    ∃ d, allow d = true ∧ d ∈ deletionCounts core (accepts q) n e quota := by
  rw [graph_iff]
  simp only [casesFor,List.mem_flatMap,List.mem_filter,List.mem_range,List.mem_map,
    decide_eq_true_eq,deletionCounts,feasible,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨s,⟨d,⟨lt,ok⟩,kept,⟨mem,small,le⟩,rfl⟩,cert⟩
    have he := Nat.le_trans (choices_spec.mp mem).length_le bound
    refine ⟨d,ok,lt,kept,mem,⟨small,le⟩,?_⟩
    rw [fixed_iff core (accepts q) aligned le]
    exact (scenario_iff core q aligned ⟨_,_,kept⟩ le he).mp cert
  · rintro ⟨d,ok,lt,kept,mem,⟨small,le⟩,good⟩
    have he := Nat.le_trans (choices_spec.mp mem).length_le bound
    refine ⟨⟨_,quota (n+e.length-d),kept⟩,⟨d,⟨lt,ok⟩,kept,⟨mem,small,le⟩,rfl⟩,?_⟩
    exact (scenario_iff core q aligned _ le he).mpr ((fixed_iff core (accepts q) aligned le kept).mp good)

variable {k : Nat} (v : Fin k → Nat → Bool)
def HasCore (n b : Nat) :=
  ∃ c, c.Sublist (List.range n) ∧ n ≤ c.length + b ∧
    ∃ l : List (Fin c.length), Arranges (restrictTo v c) l

def reduce (n b : Nat) (goal : Formula (Fin k)) (allow : Nat → Bool)
    (quota : Nat → Nat) : Graph b :=
  match Two.findCore v n b with
  | none => ⟨fun _ => [],fun _ => []⟩
  | some (c,e) =>
    graph (restrictTo v c) goal c.length b
      (casesFor c.length (e.map fun i x => v x i) allow quota)

theorem membership (n b : Nat) (goal : Formula (Fin k)) (allow : Nat → Bool)
    (quota : Nat → Nat) :
    Colorful (reduce v n b goal allow quota) ↔ HasCore v n b ∧
    ∃ u, u.Sublist (List.range n) ∧ 0 < u.length ∧ allow (n-u.length) = true ∧
      accepts goal (direct v u (quota u.length)) = true := by
  unfold reduce
  cases h : Two.findCore v n b with
  | none =>
    constructor
    · rintro ⟨u,_,mem,_⟩
      have impossible : u (⟨0,by omega⟩,false) ∈ ([] : List Single) := mem _
      contradiction
    · exact fun p => False.elim ((Two.none_iff v).mp h p.1)
  | some z =>
    obtain ⟨c,e⟩ := z
    have existsCore : HasCore v n b := by
      apply Classical.byContradiction
      intro bad
      have := (Two.none_iff (n := n) (b := b) v).mpr bad
      rw [h] at this
      contradiction
    obtain ⟨perm,bound,ord⟩ := Two.found v h
    rw [split_iff _ _ ord (by simpa using bound)]
    constructor
    · rintro ⟨d,ok,mem⟩
      obtain ⟨lt,u,sub,size,good⟩ := (split_counts_iff v perm ord d).mp mem
      exact ⟨existsCore,u,sub,by omega,by rwa [show n-u.length = d by omega],good⟩
    · rintro ⟨_,u,sub,pos,ok,good⟩
      have := sub.length_le
      rw [List.length_range] at this
      exact ⟨_,ok,(split_counts_iff v perm ord _).mpr ⟨by omega,u,sub,by omega,good⟩⟩

def colorCount (b : Nat) := (slots b).length + (cube (slots b)).length
theorem color_bound (b : Nat) :
    colorCount b = 2*(b+1) + (2*(b+1))^3 := by
  have e : (slots b).length = 2*(b+1) := by
    rw [slots,cross_length,List.length_finRange,Nat.mul_comm]
    rfl
  rw [colorCount,cube,cross_length,cross_length,e]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]

theorem choices_size {A : Type} (xs : List A) : (choices xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [choices,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]; omega

theorem flat_bound {A B : Type} (l : List A) (g : A → List B) (z : Nat)
    (h : ∀ a, (g a).length ≤ z) : (l.flatMap g).length ≤ l.length*z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h a
    omega

theorem case_bound (n : Nat) (e : List (α → Bool)) (allow : Nat → Bool) (quota : Nat → Nat) :
    (casesFor n e allow quota).length ≤ (n+e.length)*2^e.length := by
  unfold casesFor
  dsimp only
  apply Nat.le_trans (flat_bound _ _ (2^e.length) ?_)
  · apply Nat.mul_le_mul_right
    simpa only [List.length_range] using
      (List.length_filter_le allow (List.range (n+e.length)))
  · intro d
    rw [List.length_map,← choices_size e]
    apply List.length_filter_le

theorem part_bounds (n b : Nat) (ss : List (Scenario α)) :
    (∀ i, ((graph core q n b ss).left i).length ≤ ss.length*(n+1)) ∧
    (∀ r, ((graph core q n b ss).right r).length ≤ ss.length*(n+1)^3) := by
  constructor
  · intro i
    unfold graph
    apply Nat.le_trans (flat_bound _ _ (n+1) ?_)
    · simp only [List.length_finRange,Nat.le_refl]
    · intro j
      simp only [List.length_map,List.length_range]
      omega
  · intro r
    unfold graph
    apply Nat.le_trans (flat_bound _ _ ((n+1)^3) ?_)
    · simp only [List.length_finRange,Nat.le_refl]
    · intro j
      rw [List.length_map]
      apply Nat.le_trans (List.length_filter_le _ _)
      rw [cube,cross_length,cross_length,List.length_range]
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

end Aligned.Almost.Membership

namespace Aligned.Almost.Membership

-- Export an ordinary colored graph: enumerate vertices and use a fixed,
-- symmetric adjacency test that never consults ballots or clauses.
variable {b : Nat}
abbrev Color (b : Nat) := Sum (Slot b) (Triple (Slot b))
abbrev Node (b : Nat) := Sum (Slot b × Single) (Triple (Slot b) × Joint)

def palette (b : Nat) : List (Color b) :=
  ((slots b).map Sum.inl) ++ ((cube (slots b)).map Sum.inr)

def color : Node b → Color b
  | .inl (i,_) => .inl i
  | .inr (r,_) => .inr r

def nodes (g : Graph b) : List (Node b) :=
  ((slots b).flatMap fun i => (g.left i).map fun x => Sum.inl (i,x)) ++
  ((cube (slots b)).flatMap fun r => (g.right r).map fun y => Sum.inr (r,y))

def edge : Node b → Node b → Bool
  | .inl (i,_), .inl (j,_) => decide (i ≠ j)
  | .inr (r,_), .inr (s,_) => decide (r ≠ s)
  | .inl (i,x), .inr (r,y) => adjacent i x r y
  | .inr (r,y), .inl (i,x) => adjacent i x r y

theorem symmetric (u v : Node b) : edge u v = edge v u := by
  rcases u with ⟨i,x⟩|⟨r,y⟩ <;> rcases v with ⟨j,a⟩|⟨s,z⟩ <;> simp [edge,ne_comm]

theorem loopless (u : Node b) : edge u u = false := by
  rcases u with ⟨i,x⟩|⟨r,y⟩ <;> simp [edge]

theorem palette_size (b : Nat) :
    (palette b).length = 2*(b+1) + (2*(b+1))^3 := by
  simpa only [palette,List.length_append,List.length_map,colorCount] using color_bound b

theorem all_colors (c : Color b) : c ∈ palette b := by
  rcases c with i|r
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,in_slots i,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨r,(cube_mem _ _).mpr
      ⟨in_slots _,in_slots _,in_slots _⟩,rfl⟩)

theorem left_mem (g : Graph b) (i : Slot b) (x : Single) :
    Sum.inl (i,x) ∈ nodes g ↔ x ∈ g.left i := by
  simp [nodes,in_slots]

theorem right_mem (g : Graph b) (r : Triple (Slot b)) (y : Joint) :
    Sum.inr (r,y) ∈ nodes g ↔ y ∈ g.right r := by
  simp [nodes,cube_mem,in_slots]

def Multicolored (vs : List (Node b)) : Prop :=
  ∃ choose : Color b → Node b,
    (∀ c, choose c ∈ vs ∧ color (choose c) = c) ∧
    ∀ i j, i ≠ j → edge (choose i) (choose j) = true

theorem exported (g : Graph b) : Multicolored (nodes g) ↔ Colorful g := by
  constructor
  · rintro ⟨w,mem,pair⟩
    have L (i : Slot b) : ∃ x ∈ g.left i, w (.inl i) = .inl (i,x) := by
      obtain ⟨m,c⟩ := mem (.inl i)
      cases e : w (.inl i) with
      | inl p =>
        obtain ⟨j,x⟩ := p
        rw [e] at c m
        simp [color] at c
        subst j
        exact ⟨x,(left_mem _ _ _).mp m,rfl⟩
      | inr p => rw [e] at c; cases p; contradiction
    have R (r : Triple (Slot b)) : ∃ y ∈ g.right r, w (.inr r) = .inr (r,y) := by
      obtain ⟨m,c⟩ := mem (.inr r)
      cases e : w (.inr r) with
      | inr p =>
        obtain ⟨s,y⟩ := p
        rw [e] at c m
        simp [color] at c
        subst s
        exact ⟨y,(right_mem _ _ _).mp m,rfl⟩
      | inl p => rw [e] at c; cases p; contradiction
    refine ⟨fun i => Classical.choose (L i),fun r => Classical.choose (R r),
      fun i => (Classical.choose_spec (L i)).1,fun r => (Classical.choose_spec (R r)).1,?_⟩
    intro i r
    have E := pair (.inl i) (.inr r) (by simp)
    rw [(Classical.choose_spec (L i)).2,(Classical.choose_spec (R r)).2] at E
    exact E
  · rintro ⟨u,v,L,R,A⟩
    refine ⟨Sum.elim (fun i => Sum.inl (i,u i)) (fun r => Sum.inr (r,v r)),?_,?_⟩
    · rintro (i|r)
      · exact ⟨(left_mem _ _ _).mpr (L i),rfl⟩
      · exact ⟨(right_mem _ _ _).mpr (R r),rfl⟩
    · rintro (i|r) (j|s) ne
      · exact decide_eq_true (fun h => ne (congrArg Sum.inl h))
      · exact A i s
      · exact A j r
      · exact decide_eq_true (fun h => ne (congrArg Sum.inr h))

variable {k n : Nat}
def Voting (v : Fin k → Nat → Bool) (n b : Nat) (q : Formula (Fin k))
    (allow : Nat → Bool) : Prop :=
  HasCore v n b ∧ ∃ u, u.Sublist (List.range n) ∧ 0 < u.length ∧
    allow (n-u.length) = true ∧ accepts q (direct v u (u.length/2)) = true

theorem upper (v : Fin k → Nat → Bool) (n b : Nat) (q : Formula (Fin k))
    (allow : Nat → Bool) :
    Voting v n b q allow ↔ Multicolored (nodes (reduce v n b q allow (· / 2))) := by
  rw [exported,membership]
  rfl

-- Same decision predicate for both directions. Either budget policy is admitted.
def permitted (exactBudget : Bool) (d a : Nat) :=
  if exactBudget then decide (a = d) else decide (a ≤ d)

theorem lower (G : Clique.Graph n) (pos : 0 < n) (small : k ≤ n) (mode : Bool) :
    Clique.HasClique G k ↔
    Voting (Clique.votes (Three.N n k) (Three.K k)) (Three.N n k + (Three.K k+1))
      (k+k*k+1) (Three.formula G k) (permitted mode (Three.N n k - Three.K k)) := by
  let M := Three.N n k
  let K := Three.K k
  constructor
  · intro cl
    obtain ⟨u,sub,len,h,yes⟩ := (Three.exact_iff G pos small).mpr cl
    refine ⟨Three.distance_bound n k,u,sub,h,?_,yes⟩
    rw [show M+(K+1) - u.length = M-K from by unfold M K; omega]
    cases mode <;> simp [permitted,M,K]
  · rintro ⟨_,u,sub,h,budget,yes⟩
    have len := sub.length_le
    rw [List.length_range] at len
    have le : M+(K+1)-u.length ≤ M-K := by
      unfold M K
      cases mode <;> simp [permitted] at budget <;> omega
    exact (Three.atMost_iff G pos small).mp ⟨_,le,u,sub,by unfold M K; omega,h,yes⟩

end Aligned.Almost.Membership

namespace Aligned.Almost.Membership

theorem nodup_map {A B : Type} (f : A → B)
    (inj : ∀ a a', f a = f a' → a = a') {l : List A} (h : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih rest⟩
    intro e
    obtain ⟨u,mem,eq⟩ := List.mem_map.mp e
    exact no (inj _ _ eq ▸ mem)

theorem nodup_cross {A B : Type} {l : List A} {r : List B}
    (hl : l.Nodup) (hr : r.Nodup) : (Clique.cross l r).Nodup := by
  induction l with
  | nil => simp [Clique.cross]
  | cons a l ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp hl
    rw [Clique.cross,List.flatMap_cons,List.nodup_append]
    refine ⟨nodup_map _ (fun _ _ e => congrArg Prod.snd e) hr,ih rest,?_⟩
    intro p hp u hu e
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
    subst u
    exact no ((Clique.cross_mem l r _).mp hu).1

theorem unique_colors (b : Nat) : (palette b).Nodup := by
  have h : (slots b).Nodup := nodup_cross (List.nodup_finRange _) (by decide)
  rw [palette,List.nodup_append]
  refine ⟨nodup_map _ (fun _ _ e => Sum.inl.inj e) h,
    nodup_map _ (fun _ _ e => Sum.inr.inj e) (nodup_cross h (nodup_cross h h)),?_⟩
  intro x hx y hy eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hy
  contradiction

theorem node_bound {k : Nat} (v : Fin k → Nat → Bool) (n b : Nat)
    (q : Formula (Fin k)) (allow : Nat → Bool) (quota : Nat → Nat) :
    (nodes (reduce v n b q allow quota)).length ≤
    (2*(b+1) + (2*(b+1))^3) * ((n*2^b)*(n+1)^3) := by
  rw [← color_bound]
  let cap := (n*2^b)*(n+1)^3
  suffices h : (∀ i, ((reduce v n b q allow quota).left i).length ≤ cap) ∧
      (∀ r, ((reduce v n b q allow quota).right r).length ≤ cap) by
    rw [nodes,List.length_append,colorCount,Nat.add_mul]
    exact Nat.add_le_add (flat_bound _ _ cap (fun i => by rw [List.length_map]; exact h.1 i))
      (flat_bound _ _ cap (fun r => by rw [List.length_map]; exact h.2 r))
  unfold reduce
  split
  · simp
  · rename_i c e found
    obtain ⟨perm,le,_⟩ := Two.found v found
    have total := perm.length_eq
    simp only [List.length_append,List.length_range] at total
    let ex := e.map fun i x => v x i
    let ss := casesFor c.length ex allow quota
    have E : ss.length ≤ n*2^b := by
      apply Nat.le_trans (case_bound _ _ _ _)
      simp only [ex,List.length_map,total]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)
    obtain ⟨hl,hr⟩ := part_bounds (restrictTo v c) q c.length b ss
    have bound : c.length+1 ≤ n+1 := by omega
    have pow : n+1 ≤ (n+1)^3 := by
      simpa using (Nat.pow_le_pow_right (n := n+1) (by omega) (show 1 ≤ 3 by decide))
    exact ⟨fun i => Nat.le_trans (hl i) (Nat.mul_le_mul E (Nat.le_trans bound pow)),
      fun r => Nat.le_trans (hr r) (Nat.mul_le_mul E (Nat.pow_le_pow_left bound 3))⟩

end Aligned.Almost.Membership
