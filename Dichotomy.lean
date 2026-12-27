import Membership

namespace Aligned.Almost.FixedWidth
open Aligned.Almost.Membership

variable {α : Type} {r b n k : Nat}

-- Raw list syntax includes shorter clauses and the empty clause.
abbrev CNF (α : Type) := List (List (α × Bool))
def Bounded (r : Nat) (q : CNF α) := ∀ p ∈ q, p.length ≤ r
def sat (q : CNF α) (w : α → Bool) :=
  q.all fun p => p.any fun l => w l.1 == l.2

def Win (v : Fin k → Nat → Bool) (n b : Nat) (q : CNF (Fin k)) (allow : Nat → Bool) :=
  HasCore v n b ∧ ∃ u, u.Sublist (List.range n) ∧ 0 < u.length ∧
    allow (n-u.length) = true ∧ sat q (direct v u (u.length/2)) = true

-- Enumerate all length-r words, including repetitions.
def tuples (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | d+1 => (Clique.cross l (tuples l d)).map fun p => p.1 :: p.2

theorem tuples_mem {l w : List α} :
    w ∈ tuples l r ↔ w.length = r ∧ ∀ a ∈ w, a ∈ l := by
  induction r generalizing w with
  | zero => cases w <;> simp [tuples]
  | succ r ih =>
    rw [tuples,List.mem_map]
    constructor
    · rintro ⟨⟨x,xs⟩,h,rfl⟩
      obtain ⟨head,tail⟩ := (Clique.cross_mem _ _ _).mp h
      obtain ⟨len,all⟩ := ih.mp tail
      exact ⟨by simp [len],fun a ha => (List.mem_cons.mp ha).elim
        (fun e => e.symm ▸ head) (all a)⟩
    · rintro ⟨len,all⟩
      cases w with
      | nil => simp at len
      | cons x xs =>
        exact ⟨(x,xs),(Clique.cross_mem _ _ _).mpr
          ⟨all x (by simp),ih.mpr ⟨by simpa using len,fun a ha => all a (by simp [ha])⟩⟩,rfl⟩

theorem tuples_size (l : List α) (r : Nat) : (tuples l r).length = l.length^r := by
  induction r with
  | zero => simp [tuples]
  | succ r ih => rw [tuples,List.length_map,Clique.cross_length,ih,Nat.pow_succ,Nat.mul_comm]

abbrev Key (b : Nat) := List (Slot b)
abbrev Row (b : Nat) := List (Slot b × Nat)
abbrev Vertex (b : Nat) := Nat × Row b
def keys (b r : Nat) := tuples (slots b) r
def color (w : Row b) := w.map Prod.fst
def label (x : Slot b → Nat) (l : Key b) := l.map fun i => (i,x i)

theorem key_mem (l : Key b) : l ∈ keys b r ↔ l.length = r :=
  tuples_mem.trans ⟨And.left, fun h => ⟨h,fun i _ => in_slots i⟩⟩

theorem key_size (b r : Nat) : (keys b r).length = (2*(b+1))^r := by
  rw [keys,tuples_size,slots,Clique.cross_length,List.length_finRange,Nat.mul_comm]
  rfl

theorem color_label (x : Slot b → Nat) (l : Key b) : color (label x l) = l := by
  simp [color,label,Function.comp_def]

theorem labeled (x : Slot b → Nat) (l : Key b) (i : Slot b) (a : Nat) :
    (i,a) ∈ label x l ↔ i ∈ l ∧ x i = a := by simp only [label,List.mem_map,Prod.mk.injEq]; grind

def pad (b r : Nat) (l : Key b) : Key b := l ++ List.replicate (r-l.length) (⟨0,by omega⟩,false)
theorem padded {l : Key b} (h : l.length ≤ r) :
    pad b r l ∈ keys b r ∧ l ⊆ pad b r l := by
  rw [key_mem]
  exact ⟨by simp only [pad,List.length_append,List.length_replicate]; omega,
    fun _ hx => List.mem_append_left _ hx⟩

def agree (w z : Row b) := w.all fun a => z.all fun d =>
  decide (a.1 = d.1 → a.2 = d.2)

theorem agree_iff (w z : Row b) : agree w z = true ↔
    ∀ i a d, (i,a) ∈ w → (i,d) ∈ z → a = d := by
  simp only [agree,List.all_eq_true]
  constructor
  · exact fun h i a d ha hd => of_decide_eq_true (h _ ha _ hd) rfl
  · rintro h ⟨i,a⟩ ha ⟨j,d⟩ hd
    apply decide_eq_true
    change i = j → a = d
    rintro rfl
    exact h _ _ _ ha hd

def edge (u v : Vertex b) :=
  decide (color u.2 ≠ color v.2) && decide (u.1 = v.1) && agree u.2 v.2

theorem symmetric (u v : Vertex b) : edge u v = edge v u := by
  apply Bool.eq_iff_iff.mpr
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq,agree_iff]
  constructor <;> rintro ⟨⟨ne,e⟩,h⟩ <;>
    exact ⟨⟨Ne.symm ne,e.symm⟩,fun i a d ha hd => (h i d a hd ha).symm⟩

theorem loopless (v : Vertex b) : edge v v = false := by simp [edge]

def Multicolored (r : Nat) (vs : List (Vertex b)) : Prop :=
  ∃ pick : Key b → Vertex b,
    (∀ l ∈ keys b r, pick l ∈ vs ∧ color (pick l).2 = l) ∧
    ∀ l ∈ keys b r, ∀ t ∈ keys b r, l ≠ t → edge (pick l) (pick t) = true

-- Overlap consistency glues all local words into a single assignment.
theorem glue (pos : 0 < r) (vs : List (Vertex b))
    (coherent : ∀ u ∈ vs, agree u.2 u.2 = true) :
    Multicolored r vs ↔ ∃ (j : Nat) (x : Slot b → Nat), ∀ l ∈ keys b r, (j,label x l) ∈ vs := by
  constructor
  · rintro ⟨pick,mem,join⟩
    have compat (l) (hl : l ∈ keys b r) (t) (ht : t ∈ keys b r) :
        (pick l).1 = (pick t).1 ∧ agree (pick l).2 (pick t).2 = true := by
      by_cases e : l = t
      · subst t; exact ⟨rfl,coherent _ (mem l hl).1⟩
      · have a := join l hl t ht e
        simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at a
        exact ⟨a.1.2,a.2⟩
    have get (i : Slot b) : ∃ z, ∀ l ∈ keys b r, ∀ a, (i,a) ∈ (pick l).2 → z = a := by
      obtain ⟨ok,sub⟩ := padded (r := r) (l := [i]) (by simp; omega)
      have inc : i ∈ color (pick (pad b r [i])).2 := by rw [(mem _ ok).2]; exact sub (by simp)
      obtain ⟨⟨u,z⟩,hz,eq⟩ := List.mem_map.mp inc
      change u = i at eq
      subst u
      exact ⟨z,fun l hl a ha => (agree_iff _ _).mp (compat _ ok l hl).2 i z a hz ha⟩
    let x := fun i => Classical.choose (get i)
    obtain ⟨empty,_⟩ := padded (r := r) (b := b) (l := []) (by simp)
    refine ⟨(pick (pad b r [])).1,x,?_⟩
    intro l hl
    have e : label x l = (pick l).2 := by
      conv => lhs; arg 2; rw [← (mem l hl).2]
      rw [label,color,List.map_map]
      have same : (pick l).2.map ((fun i => (i,x i)) ∘ Prod.fst) = (pick l).2.map id := by
        apply List.map_congr_left
        rintro ⟨i,a⟩ ha
        exact Prod.ext rfl (Classical.choose_spec (get i) l hl a ha)
      exact same.trans (List.map_id _)
    rw [(compat _ empty _ hl).1,e]
    exact (mem l hl).1
  · rintro ⟨j,x,mem⟩
    refine ⟨fun l => (j,label x l),fun l hl => ⟨mem l hl,color_label _ _⟩,?_⟩
    intro l _ t _ ne
    simp only [edge,color_label,Bool.and_eq_true,decide_eq_true_eq,agree_iff,labeled]
    exact ⟨⟨ne,True.intro⟩,fun _ _ _ a d => a.2.symm.trans d.2⟩

variable (core : α → Nat → Bool) (q : CNF α)

-- A clause can be deferred only when at least one required slot is absent.
def checkLit (n : Nat) (s : Scenario α) (w : Row b) (l : α × Bool) :=
  let i := useSlot core b s l.1
  decide (i ∉ color w) ||
    w.any fun z => decide (z.1 = i) && literal core n s l z.2

def checkRow (n : Nat) (s : Scenario α) (w : Row b) :=
  agree w w &&
  (w.all fun u => w.all fun v =>
    decide (rank s.m s.t u.1 ≤ rank s.m s.t v.1 → u.2 ≤ v.2)) &&
  q.all fun p => p.any (checkLit core n s w)

theorem checkLit_iff (n : Nat) (s : Scenario α) (x : Slot b → Nat) (l : Key b)
    (a : α × Bool) :
    checkLit core n s (label x l) a = true ↔
      useSlot core b s a.1 ∉ l ∨ (predicted core n s x a.1 == a.2) = true := by
  simp only [checkLit,color_label,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    Bool.and_eq_true]
  let i := useSlot core b s a.1
  constructor
  · rintro (absent | ⟨⟨u,d⟩,mem,eq,ok⟩)
    · exact Or.inl absent
    · change u = i at eq
      subst u
      obtain ⟨_,rfl⟩ := (labeled _ _ _ _).mp mem
      exact Or.inr ok
  · intro h
    by_cases e : i ∈ l
    · exact Or.inr ⟨(i,x i),(labeled _ _ _ _).mpr ⟨e,rfl⟩,rfl,h.resolve_left (fun no => no e)⟩
    · exact Or.inl e

theorem local_spec (wide : 2 ≤ r) (width : Bounded r q) (n : Nat) (s : Scenario α)
    (x : Slot b → Nat) :
    (∀ l ∈ keys b r, checkRow core q n s (label x l) = true) ↔
    Fits s.m s.t x ∧ sat q (predicted core n s x) = true := by
  simp only [checkRow,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,checkLit_iff,sat]
  constructor
  · intro h
    constructor
    · intro i j le
      obtain ⟨hl,sub⟩ := padded (l := [i,j]) (r := r) (by simpa only [List.length_cons,List.length_nil] using wide)
      have a := (h _ hl).1.2 (i,x i) ((labeled _ _ _ _).mpr ⟨sub (by simp),rfl⟩)
        (j,x j) ((labeled _ _ _ _).mpr ⟨sub (by simp),rfl⟩)
      exact of_decide_eq_true a le
    · intro p hp
      let used := p.map (fun a => useSlot core b s a.1)
      obtain ⟨hl,sub⟩ := padded (l := used) (r := r) (by simpa [used] using width p hp)
      obtain ⟨a,ha,ok⟩ := (h _ hl).2 p hp
      exact ⟨a,ha,ok.resolve_left (fun no => no (sub (List.mem_map.mpr ⟨a,ha,rfl⟩)))⟩
  · rintro ⟨fit,yes⟩ l _
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [agree_iff]
      intro i a d ha hd
      exact ((labeled _ _ _ _).mp ha).2.symm.trans ((labeled _ _ _ _).mp hd).2
    · rintro ⟨i,a⟩ ha ⟨j,d⟩ hd
      obtain ⟨_,rfl⟩ := (labeled _ _ _ _).mp ha
      obtain ⟨_,rfl⟩ := (labeled _ _ _ _).mp hd
      exact decide_eq_true (fit i j)
    · intro p hp
      obtain ⟨a,ha,ok⟩ := yes p hp
      exact ⟨a,ha,Or.inr ok⟩

-- Generate only r coordinates at once. The tag is the index in ss.
def rows (n b r : Nat) (s : Scenario α) :=
  (tuples (Clique.cross (slots b) (List.range (n-s.m+1))) r).filter (checkRow core q n s)

def build (n b r : Nat) (ss : List (Scenario α)) : List (Vertex b) :=
  (List.finRange ss.length).flatMap fun j =>
    (rows core q n b r ss[j.val]).map fun w => (j.val,w)

theorem build_mem {ss : List (Scenario α)} {j : Nat} {w : Row b} :
    (j,w) ∈ build core q n b r ss ↔ ∃ h : j < ss.length, w ∈ rows core q n b r ss[j] := by
  rw [build,List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,hi⟩,_,mem⟩
    obtain ⟨z,hz,e⟩ := List.mem_map.mp mem
    change (i,z) = (j,w) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨hi,hz⟩
  · rintro ⟨h,mem⟩
    exact ⟨⟨j,h⟩,List.mem_finRange _,List.mem_map.mpr ⟨w,mem,rfl⟩⟩

theorem rows_iff (wide : 2 ≤ r) (width : Bounded r q) (n : Nat) (s : Scenario α)
    (x : Slot b → Nat) :
    (∀ l ∈ keys b r, label x l ∈ rows core q n b r s) ↔
    (∀ i, x i ≤ n-s.m) ∧ Fits s.m s.t x ∧ sat q (predicted core n s x) = true := by
  rw [← local_spec core q wide width]
  simp only [rows,List.mem_filter,tuples_mem]
  constructor
  · intro h
    refine ⟨?_,fun _ hl => (h _ hl).2⟩
    intro i
    obtain ⟨hl,sub⟩ := padded (l := [i]) (r := r) (by simp; omega)
    have mem := (h _ hl).1.2 (i,x i) ((labeled _ _ _ _).mpr ⟨sub (by simp),rfl⟩)
    exact Nat.le_of_lt_succ (List.mem_range.mp ((Clique.cross_mem _ _ _).mp mem).2)
  · rintro ⟨bounds,h⟩ l hl
    refine ⟨⟨by rw [label,List.length_map]; exact (key_mem _).mp hl,?_⟩,h l hl⟩
    rintro ⟨i,z⟩ mem
    obtain ⟨_,rfl⟩ := (labeled _ _ _ _).mp mem
    exact (Clique.cross_mem _ _ _).mpr ⟨in_slots i,List.mem_range.mpr (Nat.lt_succ_of_le (bounds i))⟩

theorem build_iff (wide : 2 ≤ r) (width : Bounded r q) (n b : Nat) (ss : List (Scenario α)) :
    Multicolored r (build core q n b r ss) ↔
    ∃ s ∈ ss, ∃ x : Slot b → Nat, (∀ i, x i ≤ n-s.m) ∧ Fits s.m s.t x ∧
      sat q (predicted core n s x) = true := by
  have coherent : ∀ u ∈ build core q n b r ss, agree u.2 u.2 = true := by
    rintro ⟨j,w⟩ mem
    obtain ⟨_,hm⟩ := (build_mem core q).mp mem
    have ok := (List.mem_filter.mp hm).2
    simp only [checkRow,Bool.and_eq_true] at ok
    exact ok.1.1
  rw [glue (by omega) _ coherent]
  constructor
  · rintro ⟨j,x,h⟩
    obtain ⟨empty,_⟩ := padded (r := r) (b := b) (l := []) (by simp)
    obtain ⟨hj,_⟩ := (build_mem core q).mp (h _ empty)
    refine ⟨ss[j],List.getElem_mem _,x,(rows_iff core q wide width _ _ _).mp ?_⟩
    intro l hl
    obtain ⟨_,row⟩ := (build_mem core q).mp (h _ hl)
    exact row
  · rintro ⟨s,mem,x,h⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    exact ⟨j,x,fun l hl => (build_mem core q).mpr ⟨hj,(rows_iff core q wide width _ _ _).mpr h l hl⟩⟩

theorem scenario (aligned : ∀ a, Ordered n (core a)) (s : Scenario α)
    (hm : s.m ≤ n) (he : s.kept.length ≤ b) :
    (∃ x : Slot b → Nat, (∀ i, x i ≤ n-s.m) ∧ Fits s.m s.t x ∧
      sat q (predicted core n s x) = true) ↔
      ∃ f, Panel n s.m f ∧ sat q (result core s.m s.t s.kept f) = true := by
  constructor
  · rintro ⟨x,hx,fit,yes⟩
    obtain ⟨hf,eq⟩ := realize hm hx fit
    rw [predicted_ok core aligned s he x hf (fun i _ => eq i)] at yes
    exact ⟨_,hf,yes⟩
  · rintro ⟨f,hf,yes⟩
    obtain ⟨x,hx,fit,eq⟩ := extract hf s.t b
    rw [← predicted_ok core aligned s he x hf eq] at yes
    exact ⟨x,hx,fit,yes⟩

theorem split_iff (wide : 2 ≤ r) (width : Bounded r q) (aligned : ∀ a, Ordered n (core a)) {e : List (α → Bool)}
    (bound : e.length ≤ b) (allow : Nat → Bool) (quota : Nat → Nat) :
    Multicolored r (build core q n b r (casesFor n e allow quota)) ↔
    ∃ d, allow d = true ∧ d ∈ deletionCounts core (sat q) n e quota := by
  rw [build_iff core q wide width]
  simp only [casesFor,List.mem_flatMap,List.mem_filter,List.mem_range,List.mem_map,
    decide_eq_true_eq,deletionCounts,feasible,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨s,⟨d,⟨lt,ok⟩,kept,⟨mem,small,le⟩,rfl⟩,cert⟩
    have he := Nat.le_trans (choices_spec.mp mem).length_le bound
    refine ⟨d,ok,lt,kept,mem,⟨small,le⟩,?_⟩
    rw [fixed_iff core (sat q) aligned le]
    exact (scenario core q aligned ⟨_,_,kept⟩ le he).mp cert
  · rintro ⟨d,ok,lt,kept,mem,⟨small,le⟩,good⟩
    have he := Nat.le_trans (choices_spec.mp mem).length_le bound
    refine ⟨⟨_,quota (n+e.length-d),kept⟩,⟨d,⟨lt,ok⟩,kept,⟨mem,small,le⟩,rfl⟩,?_⟩
    exact (scenario core q aligned _ le he).mpr ((fixed_iff core (sat q) aligned le kept).mp good)

variable {k : Nat} (v : Fin k → Nat → Bool)
def reduce (n b r : Nat) (goal : CNF (Fin k)) (allow : Nat → Bool)
    (quota : Nat → Nat) : List (Vertex b) :=
  match Two.findCore v n b with
  | none => []
  | some (c,e) =>
    build (restrictTo v c) goal c.length b r
      (casesFor c.length (e.map fun i x => v x i) allow quota)

theorem upper (n b : Nat) (goal : CNF (Fin k)) (allow : Nat → Bool)
    (wide : 2 ≤ r) (width : Bounded r goal) :
    Win v n b goal allow ↔ Multicolored r (reduce v n b r goal allow (· / 2)) := by
  symm
  unfold Win reduce
  cases h : Two.findCore v n b with
  | none =>
    constructor
    · rintro ⟨u,mem,_⟩
      obtain ⟨hl,_⟩ := padded (r := r) (b := b) (l := []) (by simp)
      have := (mem _ hl).1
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
    rw [split_iff _ _ wide width ord (by simpa using bound)]
    constructor
    · rintro ⟨d,ok,mem⟩
      obtain ⟨lt,u,sub,size,good⟩ := (split_counts_iff v perm ord d).mp mem
      exact ⟨existsCore,u,sub,by omega,by rwa [show n-u.length = d by omega],good⟩
    · rintro ⟨_,u,sub,pos,ok,good⟩
      have := sub.length_le
      rw [List.length_range] at this
      exact ⟨_,ok,(split_counts_iff v perm ord _).mpr ⟨by omega,u,sub,by omega,good⟩⟩


theorem distinct (b r : Nat) : (keys b r).Nodup := by
  have base : (slots b).Nodup := nodup_cross (List.nodup_finRange _) (by decide)
  unfold keys
  induction r with
  | zero => simp [tuples]
  | succ r ih =>
    rw [tuples]
    apply nodup_map _ _ (nodup_cross base ih)
    rintro ⟨i,l⟩ ⟨j,t⟩ e
    simp at e
    exact Prod.ext e.1 e.2

theorem output_bound (n b r : Nat) (goal : CNF (Fin k)) (allow : Nat → Bool) (quota : Nat → Nat) :
    (reduce v n b r goal allow quota).length ≤
    (n * 2^b) * ((2*(b+1))*(n+1))^r := by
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
    unfold build
    apply Nat.le_trans (flat_bound _ _ (((2*(b+1))*(n+1))^r) ?_)
    · rw [List.length_finRange]; exact Nat.mul_le_mul_right _ E
    · intro j
      rw [List.length_map,rows]
      apply Nat.le_trans (List.length_filter_le _ _)
      rw [tuples_size,Clique.cross_length,List.length_range]
      have len : (slots b).length = 2*(b+1) := by
        rw [slots,Clique.cross_length,List.length_finRange,Nat.mul_comm]; rfl
      rw [len]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _

-- Width at most two. An empty clause makes the whole formula false.
def pairs : CNF α → Two.Goal α :=
  List.filterMap fun p => match p with
    | [] => none
    | [a] => some (a,a)
    | a::b::_ => some (a,b)

theorem binary_sat (width : Bounded 2 q) (ne : ∀ p ∈ q, p ≠ []) (w : α → Bool) :
    sat q w = Two.test (pairs q) w := by
  induction q with
  | nil => rfl
  | cons p q ih =>
    have len := width p (by simp)
    have h := ih (fun a ha => width a (by simp [ha])) (fun a ha => ne a (by simp [ha]))
    unfold sat Two.test pairs at *
    cases p with
    | nil => exact False.elim (ne [] (by simp) rfl)
    | cons a rest =>
      cases rest with
      | nil => simp [h]
      | cons b tail =>
        have z : tail = [] := by
          simp only [List.length_cons] at len
          exact List.length_eq_zero_iff.mp (by omega)
        subst tail
        simp [h]

def decideSmall (n b : Nat) (goal : CNF (Fin k)) (allow : Nat → Bool) :=
  if goal.any List.isEmpty then false else
    match Two.solve v n b (pairs goal) (· / 2) with
    | none => false
    | some ds => ds.any allow

theorem small (goal : CNF (Fin k)) (allow : Nat → Bool) (width : Bounded 2 goal) :
    decideSmall v n b goal allow = true ↔ Win v n b goal allow := by
  unfold decideSmall
  split
  · rename_i empty
    obtain ⟨p,hp,ep⟩ := List.any_eq_true.mp empty
    have : p = [] := by simpa using ep
    subst p
    constructor
    · intro h; contradiction
    · rintro ⟨_,u,_,_,_,yes⟩
      have e := List.all_eq_true.mp yes [] hp
      contradiction
  · rename_i notEmpty
    have ne : ∀ p ∈ goal, p ≠ [] := by
      rintro _ hp rfl
      exact notEmpty (List.any_eq_true.mpr ⟨[],hp,rfl⟩)
    cases h : Two.solve v n b (pairs goal) (· / 2) with
    | none =>
      constructor
      · intro a; contradiction
      · exact fun a => False.elim ((Two.reject v _ _).mp h a.1)
    | some ds =>
      have has : HasCore v n b := by
        apply Classical.byContradiction
        intro no
        have bad := (Two.reject (n := n) (b := b) v (pairs goal) (· / 2)).mpr no
        rw [h] at bad
        contradiction
      rw [List.any_eq_true]
      constructor
      · rintro ⟨d,mem,ok⟩
        obtain ⟨lt,u,sub,len,yes⟩ := (Two.correct v h d).mp mem
        exact ⟨has,u,sub,by omega,by rwa [show n-u.length = d by omega],
          by rw [binary_sat goal width ne]; exact yes⟩
      · rintro ⟨_,u,sub,pos,ok,yes⟩
        have le := sub.length_le
        rw [List.length_range] at le
        rw [binary_sat goal width ne] at yes
        exact ⟨_,(Two.correct v h _).mpr ⟨by omega,u,sub,by omega,yes⟩,ok⟩

-- Three-literal instances embed unchanged when the maximum width is larger.
def lift3 (f : Formula α) : CNF α :=
  f.map fun a => [a.1,a.2.1,a.2.2]

theorem lift_width (f : Formula α) (h : 3 ≤ r) : Bounded r (lift3 f) := by
  intro p hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  exact h

theorem lift_sat (f : Formula α) (w : α → Bool) : sat (lift3 f) w = accepts f w := by
  simp only [sat,lift3,List.all_map,Function.comp_def,List.any_cons,List.any_nil,
    Bool.or_false,accepts,Bool.or_assoc]

theorem hardness (G : Clique.Graph n) (pos : 0 < n) (le : k ≤ n)
    (mode : Bool) (wide : 3 ≤ r) :
    Bounded r (lift3 (Three.formula G k)) ∧
    (Clique.HasClique G k ↔
      Win (Clique.votes (Three.N n k) (Three.K k)) (Three.N n k + (Three.K k+1))
        (k+k*k+1) (lift3 (Three.formula G k)) (permitted mode (Three.N n k - Three.K k))) := by
  refine ⟨lift_width _ wide,?_⟩
  simp only [Win,lift_sat]
  exact lower G pos le mode

-- One statement over all natural widths, with the same ballot and budget
-- semantics on both sides. Complexity consequences are explained in DICHOTOMY.md.
def Easy (r : Nat) : Prop :=
  ∀ {k : Nat} (v : Fin k → Nat → Bool) (n b : Nat) (q : CNF (Fin k))
    (mode : Bool) (d : Nat), Bounded r q →
    (decideSmall v n b q (permitted mode d) = true ↔ Win v n b q (permitted mode d))

def Reductions (r : Nat) : Prop :=
  (∀ {k : Nat} (v : Fin k → Nat → Bool) (n b : Nat) (q : CNF (Fin k))
    (mode : Bool) (d : Nat), Bounded r q →
    (Win v n b q (permitted mode d) ↔
      Multicolored r (reduce v n b r q (permitted mode d) (· / 2))) ∧
    (keys b r).Nodup ∧ (keys b r).length = (2*(b+1))^r ∧
    (reduce v n b r q (permitted mode d) (· / 2)).length ≤
      (n*2^b)*((2*(b+1))*(n+1))^r) ∧
  (∀ {n k : Nat} (G : Clique.Graph n), 0 < n → k ≤ n → ∀ mode : Bool,
    Bounded r (lift3 (Three.formula G k)) ∧
    (Clique.HasClique G k ↔
      Win (Clique.votes (Three.N n k) (Three.K k)) (Three.N n k + (Three.K k+1))
        (k+k*k+1) (lift3 (Three.formula G k)) (permitted mode (Three.N n k - Three.K k))))

theorem dichotomy (r : Nat) : (r ≤ 2 → Easy r) ∧ (3 ≤ r → Reductions r) := by
  constructor
  · intro le k v n b q mode d width
    exact small v q _ (fun p hp => Nat.le_trans (width p hp) le)
  · intro ge
    constructor
    · intro k v n b q mode d width
      exact ⟨upper v n b q _ (by omega) width,distinct _ _,key_size _ _,output_bound v _ _ _ _ _ _⟩
    · intro n k G pos le mode
      exact hardness G pos le mode ge

end Aligned.Almost.FixedWidth

namespace Aligned.Almost.FixedWidth
open Aligned.Almost.Membership

-- No output vertex has a color outside the palette, including when
-- the structural budget is insufficient and the graph is empty.
theorem vertex_color {k n b r : Nat} (v : Fin k → Nat → Bool) (q : CNF (Fin k))
    (allow : Nat → Bool) (quota : Nat → Nat) {u : Vertex b}
    (h : u ∈ reduce v n b r q allow quota) : color u.2 ∈ keys b r := by
  rcases u with ⟨j,w⟩
  unfold reduce at h
  split at h
  · contradiction
  · obtain ⟨_,mem⟩ := (build_mem _ _).mp h
    have len := (tuples_mem.mp (List.mem_filter.mp mem).1).1
    rw [key_mem,color,List.length_map]
    exact len

end Aligned.Almost.FixedWidth
