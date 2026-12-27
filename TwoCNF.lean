import Almost

namespace Aligned.Almost.Two

abbrev Var := Option (Nat × Nat)
abbrev Lit := Var × Bool
abbrev CNF := List (Lit × Lit)
abbrev Assignment := Nat → Nat → Bool

-- none denotes the Boolean constant true. The second component sets polarity.
def read (w : Assignment) (l : Lit) : Bool :=
  (match l.1 with | none => true | some (i,a) => w i a) == l.2
def yes (i a : Nat) : Lit := (some (i,a),true)
def no (i a : Nat) : Lit := (some (i,a),false)
def holds (w : Assignment) (q : CNF) := q.all fun p => read w p.1 || read w p.2
def Sat (q : CNF) : Prop := ∃ w, holds w q = true

-- w i a means f(i) < a. Each row starts false and ends true.
-- The first true entry in a later row must be strictly further right.
def shape (n m : Nat) : CNF :=
  (List.range m).flatMap fun i =>
    [(no i 0,no i 0),(yes i n,yes i n)] ++
    ((List.range (n+1)).flatMap fun a =>
      ((List.range (n+1)).filter (fun b => decide (a ≤ b))).map fun b => (no i a,yes i b)) ++
    (((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
      (List.range n).map fun a => (no j (a+1),yes i a))

def Rows (n m : Nat) (w : Assignment) :=
  ∀ i, i < m → (w i 0 = false ∧ w i n = true) ∧
    (∀ a, a ≤ n → ∀ b, b ≤ n → a ≤ b → w i a = true → w i b = true) ∧
    ∀ j, j < m → i < j → ∀ a, a < n → w j (a+1) = true → w i a = true

theorem row_iff (w : Assignment) (n m : Nat) : holds w (shape n m) = true ↔ Rows n m w := by
  have imp (a b : Bool) : ((!a || b) = true) ↔ (a = true → b = true) := by
    cases a <;> cases b <;> decide
  have bf (x : Bool) : (x == false) = !x := by cases x <;> rfl
  have bt (x : Bool) : (x == true) = x := by cases x <;> rfl
  simp only [holds,shape,List.all_flatMap,List.all_append,List.all_map,List.all_cons,
    List.all_nil, Function.comp_def,read,yes,no, bf,bt,
    Bool.or_self,Bool.and_eq_true,and_true,Bool.not_eq_eq_eq_not,Bool.not_true,
    List.all_eq_true,List.mem_range,List.mem_filter,decide_eq_true_eq,Nat.lt_succ_iff,
    imp,Rows,and_imp,and_assoc]

variable {n m t : Nat} {f : Nat → Nat} {w : Assignment}

theorem encode (h : Panel n m f) : Rows n m (fun i a => decide (f i < a)) := by
  intro i hi
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  refine ⟨⟨by omega,h.1 i hi⟩,?_,?_⟩
  · intro a _ b _ ab x; omega
  · intro j hj ij a _ x; have := h.2 i j ij hj; omega

private theorem first (p : Nat → Bool) (a : Nat) (h : p a = true) :
    ∃ b ≤ a, p b = true ∧ ∀ j < b, p j = false := by
  obtain ⟨b,hb⟩ : ∃ b, (List.range (a+1)).find? p = some b := by
    cases e : (List.range (a+1)).find? p with
    | some b => exact ⟨b,rfl⟩
    | none => exact False.elim ((List.find?_eq_none.mp e) a (by simp) h)
  obtain ⟨ok,i,hi,eq,low⟩ := List.find?_eq_some_iff_getElem.mp hb
  simp only [List.getElem_range,Bool.not_eq_eq_eq_not,Bool.not_true] at *
  subst b
  exact ⟨i,by have x : i < a+1 := by simpa using hi
              omega,ok,low⟩

theorem decode (r : Rows n m w) :
    ∃ f, Panel n m f ∧ ∀ i, i < m → ∀ a, a ≤ n → (w i a = true ↔ f i < a) := by
  have each : ∀ i, ∃ b, i < m → b ≤ n ∧ w i b = true ∧ ∀ a < b, w i a = false := by
    intro i
    by_cases hi : i < m
    · obtain ⟨b,h⟩ := first (w i) n (r i hi).1.2
      exact ⟨b,fun _ => h⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  let b := fun i => Classical.choose (each i)
  have spec (i : Nat) (hi : i < m) : b i ≤ n ∧ w i (b i) = true ∧ ∀ a < b i, w i a = false :=
    Classical.choose_spec (each i) hi
  have pos (i : Nat) (hi : i < m) : 0 < b i := by
    have z := (r i hi).1.1
    have := (spec i hi).2.1
    by_cases e : b i = 0
    · rw [e,z] at this; contradiction
    · omega
  have eq (i : Nat) (hi : i < m) (a : Nat) (ha : a ≤ n) :
      w i a = true ↔ b i - 1 < a := by
    obtain ⟨bound,y,low⟩ := spec i hi
    constructor
    · intro u
      by_cases e : a < b i
      · rw [low a e] at u; contradiction
      · have := pos i hi; omega
    · intro e
      exact (r i hi).2.1 _ bound a ha (by omega) y
  refine ⟨fun i => b i - 1, ⟨?_,?_⟩,eq⟩
  · intro i hi
    have := (spec i hi).1
    have := pos i hi
    change b i - 1 < n
    omega
  · intro i j ij hj
    have hi : i < m := by omega
    have := (spec j hj).1
    have := pos j hj
    apply (eq i hi (b j - 1) (by omega)).mp
    apply (r i hi).2.2 j hj ij _ (by omega)
    rw [Nat.sub_add_cancel (by omega)]
    exact (spec j hj).2.1

end Aligned.Almost.Two

namespace Aligned.Almost.Two
variable {n m t : Nat} {f : Nat → Nat} {w : Assignment}

def translate (n m t c : Nat) (p : Nat → Bool) : Lit :=
  if t < c then (none,true)
  else if m ≤ t-c then (none,false)
  else if p 0 then yes (t-c) ((List.range n).countP p)
  else no (m-1-(t-c)) (n-(List.range n).countP p)

theorem translate_ok (hf : Panel n m f)
    (hw : ∀ i, i < m → ∀ a, a ≤ n → (w i a = true ↔ f i < a))
    (p : Nat → Bool) (hp : Ordered n p) (c : Nat) :
    read w (translate n m t c p) = combined m t c (p ∘ f) := by
  have cb : (List.range n).countP p ≤ n := by
    simpa using (List.countP_le_length (l := List.range n) (p := p))
  have cm : (List.range m).countP (p ∘ f) ≤ m := by
    simpa using (List.countP_le_length (l := List.range m) (p := p ∘ f))
  unfold translate
  split
  · simp [read,combined]; omega
  split
  · simp [read,combined]; omega
  rename_i small active
  have ht : t-c < m := by omega
  have e : combined m t c (p ∘ f) = wins m (t-c) (p ∘ f) := by
    simp only [combined,wins,decide_eq_decide]; omega
  rw [e]
  split
  · rename_i left
    have down : ∀ i j, i ≤ j → j < n → p j = true → p i = true := by
      rcases hp with d | u
      · exact d
      · exact fun i j ij hj _ => u 0 i (by omega) (by omega) left
    have d := (pivot ht (p ∘ f)).1
      (fun _ j ij hj => down _ _ (hf.mono ij hj) (hf.1 j hj))
    rw [d,Function.comp_apply,← (pivot (hf.1 _ ht) p).1 down]
    apply Bool.eq_iff_iff.mpr
    simpa [read,yes,wins] using hw _ ht _ cb
  · rename_i left
    have up : ∀ i j, i ≤ j → j < n → p i = true → p j = true := by
      rcases hp with d | u
      · exact fun i j ij hj a => False.elim (left (d 0 i (by omega) (by omega) a))
      · exact u
    let r := m-1-(t-c)
    have hr : r < m := by unfold r; omega
    have fr := hf.1 r hr
    have d := (pivot ht (p ∘ f)).2
      (fun _ j ij hj => up _ _ (hf.mono ij hj) (hf.1 j hj))
    have z := (pivot (show n-1-f r < n by omega) p).2 up
    rw [show n-1-(n-1-f r) = f r by omega] at z
    rw [d,Function.comp_apply]
    change read w (no r _) = p (f r)
    rw [← z]
    apply Bool.eq_iff_iff.mpr
    simp only [read,no,beq_iff_eq,wins,decide_eq_true_eq]
    have a := hw r hr (n-(List.range n).countP p) (by omega)
    cases b : w r (n-(List.range n).countP p) <;> simp [b] at a ⊢ <;> omega

abbrev Goal (α : Type) := List ((α × Bool) × (α × Bool))
variable {α : Type}
def test (q : Goal α) (v : α → Bool) :=
  q.all fun p => (v p.1.1 == p.1.2) || (v p.2.1 == p.2.2)

def signed (l : Lit) (b : Bool) : Lit := (l.1,l.2 == b)
theorem signed_ok (a : Assignment) (l : Lit) (b : Bool) :
    read a (signed l b) = (read a l == b) := by
  unfold read signed
  cases l with
  | mk x s =>
    cases x with
    | none => cases s <;> cases b <;> rfl
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only
      cases a i j <;> cases s <;> cases b <;> rfl

variable (core : α → Nat → Bool) (q : Goal α)
def compileLit (n m t : Nat) (kept : List (α → Bool)) (l : α × Bool) :=
  signed (translate n m t (kept.countP fun b => b l.1) (core l.1)) l.2

def compile (n m t : Nat) (kept : List (α → Bool)) : CNF :=
  shape n m ++ q.map fun p => (compileLit core n m t kept p.1, compileLit core n m t kept p.2)

theorem target_ok (h : ∀ x, Ordered n (core x)) (hf : Panel n m f)
    (hw : ∀ i, i < m → ∀ a, a ≤ n → (w i a = true ↔ f i < a)) (kept : List (α → Bool)) :
    holds w (compile core q n m t kept) = true ↔
    Rows n m w ∧ test q (result core m t kept f) = true := by
  have eq (l : α × Bool) :
      read w (compileLit core n m t kept l) = (result core m t kept f l.1 == l.2) := by
    rw [compileLit,signed_ok,translate_ok hf hw _ (h _)]
    rfl
  rw [← row_iff]
  simp only [compile,holds,List.all_append,Bool.and_eq_true,List.all_map,Function.comp_def,eq,test]

theorem compile_iff (h : ∀ x, Ordered n (core x)) (kept : List (α → Bool)) :
    Sat (compile core q n m t kept) ↔
    ∃ f, Panel n m f ∧ test q (result core m t kept f) = true := by
  constructor
  · rintro ⟨w,s⟩
    have sh : holds w (shape n m) = true := by
      unfold holds compile at s
      rw [List.all_append,Bool.and_eq_true] at s
      exact s.1
    obtain ⟨f,hf,hw⟩ := decode ((row_iff w n m).mp sh)
    exact ⟨f,hf,((target_ok core q h hf hw kept).mp s).2⟩
  · rintro ⟨f,hf,good⟩
    refine ⟨fun i a => decide (f i < a),?_⟩
    exact (target_ok (w := fun i a => decide (f i < a)) core q h hf (fun _ _ _ _ => by simp) kept).mpr ⟨encode hf,good⟩

end Aligned.Almost.Two

namespace Aligned.Almost.Two
abbrev Key := Nat × Nat
abbrev Pair := Lit × Lit

def put (w : Assignment) (x : Key) (b : Bool) : Assignment :=
  fun i a => if (i,a) = x then b else w i a

def free (x : Key) (p : Pair) := decide (p.1.1 ≠ some x ∧ p.2.1 ≠ some x)
def substLit (x : Key) (b : Bool) (l : Lit) : Lit :=
  if l.1 = some x then (none, b == l.2) else l

def single (x : Key) (b : Bool) (p : Pair) : Lit :=
  let a := substLit x b p.1
  let c := substLit x b p.2
  if a.1 = none then (if a.2 then (none,true) else c)
  else (if c.2 then (none,true) else a)

theorem subst_read (w : Assignment) (x : Key) (b : Bool) (l : Lit) :
    read (put w x b) l = read w (substLit x b l) := by
  rcases l with ⟨_|⟨i,a⟩,s⟩
  · simp [substLit,read]
  · by_cases e : (i,a) = x
    · simp [substLit,read,put,e]
    · simp [substLit,read,put,e]

def ok (w : Assignment) (p : Pair) := read w p.1 || read w p.2

theorem local_ok (w : Assignment) (x : Key) (b : Bool) (p : Pair) :
    ok (put w x b) p = if free x p then ok w p else read w (single x b p) := by
  unfold ok
  rw [subst_read,subst_read]
  by_cases a : p.1.1 = some x
  · simp [single,free,substLit,a,read]
    cases b <;> cases e : p.1.2 <;> simp
  · by_cases c : p.2.1 = some x
    · simp only [free,a,c,substLit,single]
      by_cases t : p.1.1 = none
      · cases b <;> cases u : p.1.2 <;> cases v : p.2.2 <;> simp [read,t,u]
      · cases b <;> cases v : p.2.2 <;> simp [read,t]
    · simp [free,substLit,a,c]

-- Eliminating x: unaffected clauses remain. The two possible values leave
-- two conjunctions of units, whose disjunction distributes into binary clauses.
def units (x : Key) (b : Bool) (q : CNF) :=
  ((q.filter (fun p => !free x p)).map (single x b)).filter (fun l => l != (none,true))

theorem partial_ok (w : Assignment) (x : Key) (b : Bool) (q : CNF) :
    holds (put w x b) q = true ↔ holds w (q.filter (free x)) = true ∧
      ∀ l ∈ units x b q, read w l = true := by
  change q.all (ok (put w x b)) = true ↔ (q.filter (free x)).all (ok w) = true ∧ _
  simp only [List.all_eq_true,local_ok,units,List.mem_filter,List.mem_map]
  constructor
  · intro h
    constructor
    · rintro p ⟨hp,e⟩
      simpa [e] using h p hp
    · rintro _ ⟨⟨p,⟨hp,e⟩,rfl⟩,_⟩
      simp at e
      simpa [e] using h p hp
  · rintro ⟨h,g⟩ p hp
    split
    · exact h p ⟨hp,‹_›⟩
    · rename_i e
      by_cases a : single x b p = (none,true)
      · rw [a]; rfl
      · exact g _ ⟨⟨p,⟨hp,by simp [e]⟩,rfl⟩,by simp [a]⟩

def project (x : Key) (q : CNF) :=
  (q.filter (free x) ++ ((units x false q).flatMap fun a =>
    (units x true q).map fun b => (a,b))).eraseDups

theorem project_ok (w : Assignment) (x : Key) (q : CNF) :
    holds w (project x q) = true ↔ ∃ b, holds (put w x b) q = true := by
  simp only [partial_ok]
  simp only [project,holds,List.all_eq_true,List.mem_eraseDups,List.mem_append,
    List.mem_flatMap,List.mem_map,Bool.or_eq_true]
  constructor
  · intro h
    have base := fun p hp => h p (Or.inl hp)
    by_cases t : ∀ l ∈ units x false q, read w l = true
    · exact ⟨false,base,t⟩
    · refine ⟨true,base,?_⟩
      intro l hl
      apply Classical.byContradiction
      intro bad
      apply t
      intro a ha
      exact (h (a,l) (Or.inr ⟨a,ha,l,hl,rfl⟩)).resolve_right bad
  · rintro ⟨b,base,h⟩ p (hp|⟨a,ha,c,hc,rfl⟩)
    · exact base p hp
    · cases b
      · exact Or.inl (h a ha)
      · exact Or.inr (h c hc)

def eliminate : List Key → CNF → Bool
  | [], q => holds (fun _ _ => false) q
  | x :: xs, q => eliminate xs (project x q)

theorem elim_ok (xs : List Key) (q : CNF) :
    eliminate xs q = true ↔ ∃ w, (∀ i a, (i,a) ∉ xs → w i a = false) ∧ holds w q = true := by
  induction xs generalizing q with
  | nil =>
    constructor
    · exact fun h => ⟨_,fun _ _ _ => rfl,h⟩
    · rintro ⟨w,hw,h⟩
      have e : w = fun _ _ => false := funext fun i => funext fun a => hw i a (by simp)
      rw [e] at h
      exact h
  | cons x xs ih =>
    rw [eliminate,ih]
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨b,s⟩ := (project_ok w x q).mp h
      refine ⟨_,?_,s⟩
      intro i a no
      simp at no
      simp [put,no.1,hw i a no.2]
    · rintro ⟨w,hw,h⟩
      refine ⟨put w x false,?_,(project_ok _ _ _).mpr ⟨w x.1 x.2,?_⟩⟩
      · intro i a no
        unfold put
        split
        · rfl
        · exact hw i a (by simp [no,‹(i,a) ≠ x›])
      · have e : put (put w x false) x (w x.1 x.2) = w := by
          funext i a
          by_cases t : (i,a) = x
          · subst x; simp [put]
          · simp [put,t]
        rwa [e]

def keys (q : CNF) : List Key :=
  (q.flatMap fun p => [p.1.1.getD (0,0),p.2.1.getD (0,0)]).eraseDups

def check (q : CNF) := eliminate (keys q) q

theorem check_ok (q : CNF) : check q = true ↔ Sat q := by
  rw [check,elim_ok]
  constructor
  · exact fun ⟨w,_,h⟩ => ⟨w,h⟩
  · rintro ⟨w,h⟩
    let v := fun i a => if (i,a) ∈ keys q then w i a else false
    refine ⟨v,fun i a t => by simp [v,t],?_⟩
    have same (l : Lit) (mem : l.1.getD (0,0) ∈ keys q) : read v l = read w l := by
      rcases l with ⟨_|⟨i,a⟩,b⟩
      · rfl
      · change (i,a) ∈ keys q at mem
        simp [read,v,mem]
    apply List.all_eq_true.mpr
    intro p hp
    have left := same p.1 (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨p,hp,by simp⟩))
    have right := same p.2 (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨p,hp,by simp⟩))
    simp only [left,right]
    exact List.all_eq_true.mp h p hp

end Aligned.Almost.Two

namespace Aligned.Almost.Two

variable {α : Type} (core : α → Nat → Bool) (q : Goal α)

def search (n : Nat) (exceptions : List (α → Bool)) (quota : Nat → Nat) :=
  let total := n + exceptions.length
  (List.range total).filter fun d =>
    let size := total-d
    (choices exceptions).any fun kept =>
      decide (kept.length ≤ size ∧ size - kept.length ≤ n) &&
      check (compile core q n (size-kept.length) (quota size) kept)

theorem search_eq {n : Nat} (h : ∀ x, Ordered n (core x))
    (exceptions : List (α → Bool)) (quota : Nat → Nat) :
    search core q n exceptions quota = deletionCounts core (test q) n exceptions quota := by
  unfold search deletionCounts feasible
  dsimp only
  congr 1
  funext d
  congr 1
  funext kept
  by_cases b : n + exceptions.length - d - kept.length ≤ n
  · have e (t : Nat) :
        check (compile core q n (n + exceptions.length - d - kept.length) t kept) =
        fixed core (test q) n (n + exceptions.length - d - kept.length) t kept := by
      apply Bool.eq_iff_iff.mpr
      rw [check_ok,compile_iff core q h, fixed_iff core (test q) h b]
    rw [e]
  · simp [b]

variable {k : Nat} (v : Fin k → Nat → Bool)
def runTwo (n b : Nat) (goal : Goal (Fin k)) (quota : Nat → Nat) :=
  (discover v n b).map fun (c,e) =>
    search (restrictTo v c) goal c.length (e.map fun i x => v x i) quota

theorem runTwo_eq (n b : Nat) (goal : Goal (Fin k)) (quota : Nat → Nat) :
    runTwo v n b goal quota = run v n b (test goal) quota := by
  unfold runTwo run
  cases h : discover v n b with
  | none => rfl
  | some p =>
    obtain ⟨c,e⟩ := p
    simp only [Option.map_some,search_eq _ _ (discover_ok v h).2.2]

end Aligned.Almost.Two
