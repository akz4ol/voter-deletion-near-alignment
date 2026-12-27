import Almost

namespace Aligned.Almost.Clique

variable {n k : Nat}

-- Only entries above the diagonal are used. These encode an undirected simple graph.
abbrev Graph (n : Nat) := Fin n → Fin n → Bool
def vertex {f : Nat → Nat} (h : Panel n k f) (i : Fin k) : Fin n :=
  ⟨f i.val, h.1 _ i.isLt⟩

-- A clique certificate lists vertices in strictly increasing order.
def HasClique (G : Graph n) (k : Nat) : Prop :=
  ∃ f, ∃ h : Panel n k f, ∀ i j : Fin k, i < j → G (vertex h i) (vertex h j) = true

abbrev Issue (n k : Nat) := Fin ((n+1)*k+1)
def gate (n k : Nat) : Issue n k := ⟨(n+1)*k, by omega⟩
def probe (i : Fin k) (j : Fin (n+1)) : Issue n k :=
  ⟨j.val + (n+1)*i.val, by
    have := Nat.mul_le_mul_left (n+1) i.isLt
    rw [Nat.mul_succ] at this
    omega⟩

-- Probe (i,j) asks if vertex number i in the surviving order has ID < j.
def votes (n k : Nat) (x : Issue n k) (a : Nat) : Bool :=
  if x = gate n k then decide (n ≤ a)
  else if a < n then decide (a < x.val % (n+1))
  else decide (a-n < k - x.val / (n+1))

theorem probe_votes (i : Fin k) (j : Fin (n+1)) (a : Nat) :
    votes n k (probe i j) a =
    if a < n then decide (a < j.val) else decide (a-n < k-i.val) := by
  have ne : probe i j ≠ gate n k := by
    intro eq
    have val := congrArg Fin.val eq
    have := Nat.mul_le_mul_left (n+1) i.isLt
    rw [Nat.mul_succ] at this
    simp only [probe,gate] at val
    omega
  rw [votes,if_neg ne]
  simp only [probe,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,
    Nat.add_mul_div_left _ _ (Nat.succ_pos n),Nat.div_eq_of_lt j.isLt,Nat.zero_add]

-- Each clause is the disjunction of two positive and two negative literals.
-- The unit gate is conjoined separately. Padding uses the gate again.
structure Clause (n k : Nat) where
  a : Issue n k
  b : Issue n k
  c : Issue n k
  d : Issue n k

def eval (w : Issue n k → Bool) (q : Clause n k) :=
  w q.a || !w q.b || w q.c || !w q.d

def block (G : Graph n) (i j : Fin k) (u v : Fin n) : Clause n k :=
  if i < j ∧ G u v = false then
    ⟨probe i u.castSucc, probe i u.succ, probe j v.castSucc, probe j v.succ⟩
  else ⟨gate n k, gate n k, gate n k, gate n k⟩

def cross {α β : Type} (l : List α) (r : List β) :=
  l.flatMap fun a => r.map fun b => (a,b)

theorem cross_length {α β : Type} (l : List α) (r : List β) :
    (cross l r).length = l.length * r.length := by
  induction l with
  | nil => simp [cross]
  | cons a l ih => simp [cross,Nat.add_mul] at ih ⊢; omega

theorem cross_mem {α β : Type} (l : List α) (r : List β) (p : α × β) :
    p ∈ cross l r ↔ p.1 ∈ l ∧ p.2 ∈ r := by
  cases p
  simp [cross]

def clauses (G : Graph n) (k : Nat) :=
  let pairs := cross (List.finRange k) (List.finRange n)
  (cross pairs pairs).map fun q => block G q.1.1 q.2.1 q.1.2 q.2.2

def accepts (qs : List (Clause n k)) (w : Issue n k → Bool) :=
  w (gate n k) && qs.all (eval w)

theorem clause_count (G : Graph n) :
    (clauses G k).length = (k*n)*(k*n) := by
  simp only [clauses,List.length_map,cross_length,List.length_finRange]

theorem accepts_iff (G : Graph n) (w : Issue n k → Bool) :
    accepts (clauses G k) w = true ↔ w (gate n k) = true ∧
      ∀ (i j : Fin k) (u v : Fin n), eval w (block G i j u v) = true := by
  simp only [accepts, Bool.and_eq_true, clauses, List.all_eq_true,List.mem_map]
  apply and_congr_right
  intro _
  constructor
  · intro all i j u v
    exact all _ ⟨((i,u),(j,v)),by simp only [cross_mem,List.mem_finRange,and_self],rfl⟩
  · rintro all _ ⟨⟨⟨i,u⟩,⟨j,v⟩⟩,_,rfl⟩
    exact all i j u v

def extras (n k : Nat) := (List.range (k+1)).map (fun i => n+i)
def survivors (n k : Nat) (f : Nat → Nat) := (List.range k).map f ++ extras n k

theorem gate_count {s r : List Nat} (hs : s.Sublist (List.range n))
    (hr : r.Sublist (extras n k)) :
    (s ++ r).countP (votes n k (gate n k)) = r.length := by
  rw [List.countP_append, List.countP_eq_zero.mpr (by
    intro a ha
    have := List.mem_range.mp (hs.subset ha)
    simp [votes]; omega),Nat.zero_add]
  apply List.countP_eq_length.mpr
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (hr.subset ha)
  simp [votes]

theorem extra_count (i : Fin k) (j : Fin (n+1)) :
    (extras n k).countP (votes n k (probe i j)) = k-i.val := by
  rw [extras,List.countP_map]
  have e : k+1 = (k-i.val) + (i.val+1) := by omega
  conv => lhs; arg 2; arg 1; rw [e]
  rw [List.range_add,List.countP_append]
  rw [List.countP_eq_length.mpr (by
    intro a ha
    have := List.mem_range.mp ha
    simp [probe_votes, this]),List.length_range]
  rw [List.countP_eq_zero.mpr (by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    simp [probe_votes]; split <;> omega), Nat.add_zero]

theorem probe_correct {f : Nat → Nat} (h : Panel n k f) (i : Fin k) (j : Fin (n+1)) :
    direct (votes n k) (survivors n k f) k (probe i j) =
      decide ((vertex h i).val < j.val) := by
  rw [direct,survivors,List.countP_append,extra_count,List.countP_map,Nat.add_comm]
  have counts := List.countP_congr (l := List.range k)
    (p := votes n k (probe i j) ∘ f) (q := fun a => decide (f a < j.val)) (by
      intro a ha
      simp [probe_votes,h.1 a (List.mem_range.mp ha)])
  rw [counts]
  change combined k k (k-i.val) (fun a => decide (f a < j.val)) = decide (f i.val < j.val)
  by_cases z : j.val = 0
  · simp [z,combined]
  · have e : (fun a => decide (f a < j.val)) = (fun a => decide (f a ≤ j.val-1)) := by
      funext a
      simp only [decide_eq_decide]
      omega
    rw [e,read_rank h i.isLt]
    simp only [decide_eq_decide]
    omega

theorem block_correct {f : Nat → Nat} (h : Panel n k f) (G : Graph n)
    (i j : Fin k) (u v : Fin n) :
    eval (direct (votes n k) (survivors n k f) k) (block G i j u v) = true ↔
      (i < j → vertex h i = u → vertex h j = v → G u v = true) := by
  unfold block
  split
  · rename_i bad
    simp only [eval,probe_correct h,Fin.val_castSucc,Fin.val_succ,Bool.or_eq_true,
      Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not,decide_eq_true_eq,
      bad.2,Fin.ext_iff]
    simp only [bad.1,true_implies,Bool.false_eq_true]
    constructor
    · intro left e1 e2; omega
    · intro right; by_cases eq : (vertex h i).val = u.val
      · by_cases eq2 : (vertex h j).val = v.val
        · exact False.elim (right eq eq2)
        · omega
      · omega
  · rename_i good
    simp [eval]
    grind

theorem core_sub {f : Nat → Nat} (h : Panel n k f) :
    ((List.range k).map f).Sublist (List.range n) := by
  apply (select_iff (by simp : ((List.range k).map f).length = k)).mpr
  refine ⟨f,by simpa using h,?_⟩
  apply List.ext_getElem (by simp)
  intro i hi hj
  have b := h.1 i (by simpa using hi)
  simp [List.getD, b]

theorem winning_iff {f : Nat → Nat} (h : Panel n k f) (G : Graph n) :
    accepts (clauses G k) (direct (votes n k) (survivors n k f) k) = true ↔
      ∀ i j : Fin k, i < j → G (vertex h i) (vertex h j) = true := by
  rw [accepts_iff]
  simp only [block_correct h]
  constructor
  · exact fun p i j lt => p.2 i j _ _ lt rfl rfl
  · intro pair
    constructor
    · rw [direct,survivors,gate_count (core_sub h) (List.Sublist.refl _)]
      simp [extras]
    · rintro i j _ _ lt rfl rfl
      exact pair i j lt

-- Every large enough panel passing the gate has exactly k vertices and all extras.
theorem forced {u : List Nat} (sub : u.Sublist (List.range (n+(k+1))))
    (large : 2*k+1 ≤ u.length)
    (yes : direct (votes n k) u (u.length / 2) (gate n k) = true) :
    u.length = 2*k+1 ∧ ∃ f, Panel n k f ∧ u = survivors n k f := by
  rw [List.range_add] at sub
  obtain ⟨s,r,rfl,hs,hr⟩ := List.sublist_append_iff.mp sub
  change r.Sublist (extras n k) at hr
  rw [direct,gate_count hs hr,decide_eq_true_eq] at yes
  have bound := hr.length_le
  have le : (extras n k).length = k+1 := by simp [extras]
  have len := List.length_append (as := s) (bs := r)
  have size : s.length = k := by omega
  have same := hr.eq_of_length (by omega)
  obtain ⟨f,hf,eq⟩ := (select_iff size).mp hs
  rw [List.length_range] at hf
  refine ⟨by omega,f,hf,?_⟩
  rw [same,eq,survivors]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  have b := hf.1 i (by simpa using hi)
  simp [List.getD,b]

-- Target decision problem on an arbitrary binary matrix and explicit formula.
def Success {N K : Nat} (matrix : Issue N K → Nat → Bool)
    (formula : List (Clause N K)) (total d : Nat) : Prop :=
  ∃ u, u.Sublist (List.range total) ∧ u.length + d = total ∧ 0 < u.length ∧
    accepts formula (direct matrix u (u.length/2)) = true

theorem reduction (G : Graph n) (hk : k ≤ n) {d : Nat} (budget : d ≤ n-k) :
    Success (votes n k) (clauses G k) (n+(k+1)) d ↔ d = n-k ∧ HasClique G k := by
  constructor
  · rintro ⟨u,sub,len,_,yes⟩
    obtain ⟨size,f,hf,eq⟩ := forced sub (by omega) ((accepts_iff G _).mp yes).1
    refine ⟨by omega, f,hf,(winning_iff hf G).mp ?_⟩
    rw [show u.length / 2 = k by omega,eq] at yes
    exact yes
  · rintro ⟨rfl,f,hf,cl⟩
    have len : (survivors n k f).length = 2*k+1 := by
      simp [survivors,extras]; omega
    refine ⟨survivors n k f,?_,by omega,by omega,?_⟩
    · rw [List.range_add]
      exact (core_sub hf).append (List.Sublist.refl _)
    · rw [show (survivors n k f).length / 2 = k by omega]
      exact (winning_iff hf G).mpr cl

theorem exact_iff (G : Graph n) (hk : k ≤ n) :
    Success (votes n k) (clauses G k) (n+(k+1)) (n-k) ↔ HasClique G k := by
  simpa using reduction G hk (Nat.le_refl (n-k))

theorem atMost_iff (G : Graph n) (hk : k ≤ n) :
    (∃ d ≤ n-k, Success (votes n k) (clauses G k) (n+(k+1)) d) ↔ HasClique G k := by
  constructor
  · rintro ⟨d,b,s⟩
    exact ((reduction G hk b).mp s).2
  · exact fun cl => ⟨_,Nat.le_refl _,(exact_iff G hk).mpr cl⟩

-- Explicit certificate of distance at most k+1, independent of the graph.
theorem distance (n k : Nat) :
    ∃ c, c.Sublist (List.range (n+(k+1))) ∧ n+(k+1) ≤ c.length + (k+1) ∧
      ∃ l : List (Fin c.length), Arranges (restrictTo (votes n k) c) l := by
  refine ⟨List.range n,List.range_sublist.mpr (by omega),by simp, List.finRange _,List.Perm.refl _,?_⟩
  intro x
  left
  intro i j ij hj
  have val (a : Nat) (ha : a < (List.range n).length) :
      (restrictTo (votes n k) (List.range n) x ∘ idAt (List.finRange (List.range n).length)) a =
      votes n k x a := by
    simp only [Function.comp_apply,restrictTo,idAt,List.length_finRange,dif_pos ha]
    simp [List.getD, List.getElem?_eq_getElem ha]
  rw [val i (by omega),val j hj]
  rw [List.length_range] at hj
  unfold votes
  simp only [if_pos hj, if_pos (show i < n by omega)]
  split <;> simp only [decide_eq_true_eq] <;> omega

theorem solver_iff (G : Graph n) (hk : k ≤ n) :
    ∃ ds, run (votes n k) (n+(k+1)) (k+1) (accepts (clauses G k)) (· / 2) = some ds ∧
      (n-k ∈ ds ↔ HasClique G k) := by
  cases h : run (votes n k) (n+(k+1)) (k+1) (accepts (clauses G k)) (· / 2) with
  | none => exact False.elim ((run_none_iff _ _ _).mp h (distance n k))
  | some ds =>
    refine ⟨ds,rfl,?_⟩
    rw [run_iff _ h, ← exact_iff G hk]
    constructor
    · rintro ⟨_,u,sub,len,yes⟩
      exact ⟨u,sub,len,by omega,yes⟩
    · rintro ⟨u,sub,len,_,yes⟩
      exact ⟨by omega,u,sub,len,yes⟩

-- Materialize the instance. No graph oracle is used by the target evaluator.
structure Instance (n k : Nat) where
  rows : List (List Bool)
  formula : List (Clause n k)
  budget : Nat

def build (G : Graph n) (k : Nat) : Instance n k :=
  ⟨List.ofFn (fun a : Fin (n+(k+1)) =>
    List.ofFn (fun x : Issue n k => votes n k x a.val)), clauses G k, n-k⟩

def lookup (I : Instance n k) (x : Issue n k) (a : Nat) :=
  (I.rows.getD a []).getD x.val false

theorem lookup_build (G : Graph n) (x : Issue n k) {a : Nat} (ha : a < n+(k+1)) :
    lookup (build G k) x a = votes n k x a := by
  simp only [lookup,build,List.getD,List.getElem?_ofFn,dif_pos ha,Option.getD_some,dif_pos x.isLt, Fin.eta]

def Exact (I : Instance n k) :=
  Success (lookup I) I.formula I.rows.length I.budget

def AtMost (I : Instance n k) :=
  ∃ d ≤ I.budget, Success (lookup I) I.formula I.rows.length d

theorem table_iff (G : Graph n) (k d : Nat) :
    Success (lookup (build G k)) (build G k).formula (build G k).rows.length d ↔
    Success (votes n k) (clauses G k) (n+(k+1)) d := by
  have rowCount : (build G k).rows.length = n+(k+1) := by simp only [build,List.length_ofFn]
  rw [rowCount]
  have same (u : List Nat) (hs : u.Sublist (List.range (n+(k+1)))) :
      direct (lookup (build G k)) u (u.length/2) = direct (votes n k) u (u.length/2) := by
    funext x
    have c := List.countP_congr (l := u) (p := lookup (build G k) x) (q := votes n k x)
      (by intro i hi; rw [lookup_build G x (List.mem_range.mp (hs.subset hi))])
    unfold direct
    rw [c]
  constructor
  · rintro ⟨u,hs,len,pos,yes⟩
    rw [same u hs] at yes
    exact ⟨u,hs,len,pos,yes⟩
  · rintro ⟨u,hs,len,pos,yes⟩
    exact ⟨u,hs,len,pos,by rw [same u hs]; exact yes⟩

theorem table_distance (G : Graph n) (k : Nat) :
    ∃ c, c.Sublist (List.range (build G k).rows.length) ∧
      (build G k).rows.length ≤ c.length + (k+1) ∧
      ∃ l : List (Fin c.length), Arranges (restrictTo (lookup (build G k)) c) l := by
  have rowCount : (build G k).rows.length = n+(k+1) := by simp only [build,List.length_ofFn]
  rw [rowCount]
  obtain ⟨c,sub,b,l,perm,ord⟩ := distance n k
  refine ⟨c,sub,b,l,perm,?_⟩
  have e : restrictTo (lookup (build G k)) c = restrictTo (votes n k) c := by
    funext x a
    unfold restrictTo
    apply lookup_build
    by_cases ha : a < c.length
    · simp only [List.getD,List.getElem?_eq_getElem ha,Option.getD_some]
      exact List.mem_range.mp (sub.subset (List.getElem_mem ha))
    · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt ha)]; omega
  rw [e]
  exact ord

-- Count matrix cells and four references per clause, plus the gate and budget.
def words (I : Instance n k) :=
  (I.rows.map List.length).sum + 4 * I.formula.length + 2

theorem output_size (G : Graph n) (k : Nat) :
    words (build G k) = (n+(k+1))*((n+1)*k+1) + 4*((k*n)*(k*n)) + 2 := by
  have rows : ∀ r, (List.map List.length (List.ofFn (fun a : Fin r =>
      List.ofFn (fun x : Issue n k => votes n k x a.val)))).sum = r*((n+1)*k+1) := by
    intro r
    rw [List.map_ofFn]
    simp only [Function.comp_def,List.length_ofFn]
    induction r with
    | zero => simp
    | succ r ih => rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul r,Nat.add_comm]; exact congrArg (· + ((n+1)*k+1)) ih
  simp only [words,build,clause_count,rows]

theorem certified (G : Graph n) (hk : k ≤ n) :
    (Exact (build G k) ↔ HasClique G k) ∧ (AtMost (build G k) ↔ HasClique G k) ∧
    (∃ c, c.Sublist (List.range (build G k).rows.length) ∧
      (build G k).rows.length ≤ c.length + (k+1) ∧
      ∃ l : List (Fin c.length), Arranges (restrictTo (lookup (build G k)) c) l) ∧
    words (build G k) = (n+(k+1))*((n+1)*k+1) + 4*((k*n)*(k*n)) + 2 := by
  refine ⟨(table_iff G k _).trans (exact_iff G hk),?_,table_distance G k,output_size G k⟩
  unfold AtMost
  simp only [table_iff]
  exact atMost_iff G hk

end Aligned.Almost.Clique

namespace Aligned.Almost.Clique
-- A tabulation model. One operation emits one ballot bit or one clause
-- (including at most one adjacency query). Count each loop iteration,
-- including the intermediate rank/vertex pair table and Cartesian square.
private def tab {α β : Type} (f : α → β) : List α → List β × Nat
  | [] => ([],0)
  | a :: as => let (bs,cost) := tab f as; (f a :: bs,cost+1)

private theorem tab_eq {α β : Type} (f : α → β) (xs : List α) :
    tab f xs = (xs.map f,xs.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [tab,ih,List.map_cons,List.length_cons]

private def nested {α β γ : Type} (f : α → β → γ) (ys : List β) :
    List α → List (List γ) × Nat
  | [] => ([],0)
  | a :: as =>
    let (row,c) := tab (f a) ys
    let (rows,d) := nested f ys as
    (row :: rows, d + (c+1))

private theorem nested_eq {α β γ : Type} (f : α → β → γ) (ys : List β) (xs : List α) :
    nested f ys xs = (xs.map (fun a => ys.map (f a)), xs.length*(ys.length+1)) := by
  induction xs with
  | nil => simp [nested]
  | cons a xs ih => simp only [nested,tab_eq,ih,List.map_cons,List.length_cons,Nat.succ_mul xs.length]

variable {n k : Nat}
def metered (G : Graph n) (k : Nat) : Instance n k × Nat :=
  let (rows,a) := nested (fun i x => votes n k x i.val)
    (List.finRange ((n+1)*k+1)) (List.finRange (n+(k+1)))
  let (p,b) := nested Prod.mk (List.finRange n) (List.finRange k)
  let pairs := p.flatten
  let (q,c) := nested Prod.mk pairs pairs
  let (formula,d) := tab (fun z => block G z.1.1 z.2.1 z.1.2 z.2.2) q.flatten
  (⟨rows,formula,n-k⟩,a+b+c+d)

theorem construction_cost (G : Graph n) (k : Nat) :
    metered G k = (build G k,
      (n+(k+1))*((n+1)*k+1+1) + k*(n+1) + (k*n)*(k*n+1) + (k*n)*(k*n)) := by
  have mf {r : Nat} {α : Type} (f : Fin r → α) :
      (List.finRange r).map f = List.ofFn f := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  have flat {α β : Type} (l : List α) (r : List β) :
      (l.map (fun a => r.map (Prod.mk a))).flatten = cross l r := by
    simp only [cross,List.flatMap_def]
  simp only [metered,nested_eq,tab_eq,flat,cross_length,List.length_finRange,build,clauses]
  simp only [mf]

end Aligned.Almost.Clique
