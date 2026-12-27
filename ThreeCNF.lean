import Clique

namespace Aligned.Almost.Three
open Clique

variable {n k : Nat}
def K (k : Nat) := k + k*k
def N (n k : Nat) := n + (n*n)*(k*k)

def base (i : Fin k) : Fin (K k) := ⟨i.val, by unfold K; omega⟩
def aux (i j : Fin k) : Fin (K k) :=
  ⟨k + (i.val + k*j.val), by
    have := Nat.mul_le_mul_left k j.isLt
    rw [Nat.mul_succ] at this
    unfold K
    omega⟩

-- The low and high digits encode the two endpoints of one edge.
def lo (n a : Nat) := (a-n)%n
def hi (n a : Nat) := ((a-n)/n)%n
def code (n r u v : Nat) := n + (u+n*(v+n*r))
def extend (n k : Nat) (f : Nat → Nat) (a : Nat) :=
  if a < k then f a else
    code n (a-k) (f ((a-k)%k) % n) (f ((a-k)/k) % n)

theorem digits (r : Nat) {u v : Nat} (hu : u < n) (hv : v < n) :
    lo n (code n r u v) = u ∧ hi n (code n r u v) = v := by
  simp only [lo,hi,code,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (show 0 < n by omega), Nat.div_eq_of_lt hu,
    Nat.zero_add,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv,and_self]

theorem bounds (r : Nat) {u v : Nat} (hu : u < n) (hv : v < n) :
    n+n*n*r ≤ code n r u v ∧ code n r u v < n+n*n*(r+1) := by
  have b := Nat.mul_le_mul_left n hv
  rw [Nat.mul_succ] at b
  unfold code
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_succ]
  omega

theorem ext_panel (pos : 0 < n) {f : Nat → Nat} (h : Panel n k f) :
    Panel (N n k) (K k) (extend n k f) := by
  have block (i : Nat) (b : k ≤ i) :
      n+n*n*(i-k) ≤ extend n k f i ∧ extend n k f i < n+n*n*(i-k+1) := by
    rw [extend,if_neg (by omega)]
    exact bounds _ (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
  constructor
  · intro i a
    unfold K at a
    unfold N
    by_cases e : i < k
    · rw [extend,if_pos e]
      have := h.1 i e
      omega
    · have := block i (by omega)
      have := Nat.mul_le_mul_left (n*n) (show i-k+1 ≤ k*k by omega)
      omega
  · intro i j ij _
    by_cases b : j < k
    · rw [extend,if_pos (by omega),extend,if_pos b]
      exact h.2 i j ij b
    have bj := block j (by omega)
    by_cases c : i < k
    · rw [extend,if_pos c]
      have := h.1 i c
      omega
    · have := block i (by omega)
      have := Nat.mul_le_mul_left (n*n) (show i-k+1 ≤ j-k by omega)
      omega

theorem ext_aux {f : Nat → Nat} (h : Panel n k f) (i j : Fin k) :
    lo n (extend n k f (aux i j).val) = f i.val ∧
    hi n (extend n k f (aux i j).val) = f j.val := by
  simp only [aux, extend, Nat.not_lt.mpr (Nat.le_add_right _ _), if_false,
    Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,Nat.zero_add,
    Nat.mod_eq_of_lt (h.1 _ i.isLt),Nat.mod_eq_of_lt (h.1 _ j.isLt)]
  exact digits _ (h.1 _ i.isLt) (h.1 _ j.isLt)

-- An actual clause is three signed references to majority columns.
abbrev Lit (n k : Nat) := Issue (N n k) (K k) × Bool
abbrev Triple (n k : Nat) := Lit n k × Lit n k × Lit n k
abbrev W (n k : Nat) := Issue (N n k) (K k) → Bool

def lit (w : W n k) (x : Lit n k) := w x.1 == x.2
def sat (w : W n k) (cs : List (Triple n k)) :=
  cs.all fun q => lit w q.1 || lit w q.2.1 || lit w q.2.2
def unit (x : Lit n k) : Triple n k := (x,x,x)
def cut (r : Fin (K k)) (a : Nat) (sign : Bool) : Lit n k :=
  (probe r ⟨min a (N n k), by omega⟩, sign)

def imply (r : Fin (K k)) (a : Nat) (l : Lit n k) : Triple n k :=
  (cut r a true, cut r (a+1) false, l)

def edge (G : Graph n) (u v : Nat) : Bool :=
  if h : u < n ∧ v < n then G ⟨u,h.1⟩ ⟨v,h.2⟩ else false

-- Fixing an auxiliary ID triggers four endpoint inequalities and an edge check.
def constraints (G : Graph n) (i j : Fin k) (a : Nat) : List (Triple n k) :=
  let u := lo n a
  let v := hi n a
  [imply (aux i j) a (cut (base i) u false),
   imply (aux i j) a (cut (base i) (u+1) true),
   imply (aux i j) a (cut (base j) v false),
   imply (aux i j) a (cut (base j) (v+1) true),
   imply (aux i j) a (gate _ _, decide (i < j → edge G u v = true))]

def formula (G : Graph n) (k : Nat) : List (Triple n k) :=
  [unit (gate _ _,true)] ++
  ((List.finRange k).map fun i => unit (cut (base i) n true)) ++
  ((cross (List.finRange k) (List.finRange k)).flatMap fun q =>
    (List.range (N n k)).flatMap (constraints G q.1 q.2))

def outcome3 (n k : Nat) (f : Nat → Nat) : W n k :=
  direct (votes (N n k) (K k)) (survivors (N n k) (K k) f) (K k)

variable {f : Nat → Nat}
theorem cut_ok (h : Panel (N n k) (K k) f) (r : Fin (K k)) (a : Nat) (b : Bool) :
    lit (outcome3 n k f) (cut r a b) = true ↔ decide (f r.val < a) = b := by
  simp only [lit,cut,outcome3,probe_correct h,vertex,beq_iff_eq]
  have := h.1 _ r.isLt
  have e : (f r.val < min a (N n k)) = (f r.val < a) := propext (by omega)
  simp [e]

def valid (w : W n k) (q : Triple n k) := lit w q.1 || lit w q.2.1 || lit w q.2.2

theorem gate_ok (h : Panel (N n k) (K k) f) :
    outcome3 n k f (gate _ _) = true := by
  unfold outcome3 direct survivors
  rw [List.countP_append] -- gate only
  have e := gate_count (core_sub h) (List.Sublist.refl (extras (N n k) (K k)))
  rw [List.countP_append] at e
  rw [e]
  simp [extras]

theorem implies_ok (h : Panel (N n k) (K k) f) (r : Fin (K k)) (a : Nat) (l : Lit n k) :
    valid (outcome3 n k f) (imply r a l) = true ↔ (f r.val = a → lit (outcome3 n k f) l = true) := by
  simp only [valid,imply,Bool.or_eq_true,cut_ok h,decide_eq_true_eq,decide_eq_false_iff_not]
  by_cases e : f r.val = a
  · simp [e]
  · have : f r.val < a ∨ ¬ f r.val < a+1 := by omega
    simp only [e,this,false_implies,true_or]

theorem clauses_ok (h : Panel (N n k) (K k) f) (G : Graph n) (i j : Fin k) (a : Nat) :
    sat (outcome3 n k f) (constraints G i j a) = true ↔
      (f (aux i j).val = a →
        f i.val = lo n a ∧ f j.val = hi n a ∧ (i < j → edge G (f i.val) (f j.val) = true)) := by
  change (constraints G i j a).all (valid (outcome3 n k f)) = true ↔ _
  simp only [constraints,List.all_cons,List.all_nil,Bool.and_eq_true,and_true,
    implies_ok h,cut_ok h,decide_eq_true_eq,decide_eq_false_iff_not,base]
  simp only [lit,gate_ok h,beq_iff_eq,eq_comm (a := true),decide_eq_true_eq]
  by_cases e : f (aux i j).val = a
  · simp only [e,true_implies]
    constructor
    · rintro ⟨x,y,z,t,p⟩
      have a1 : f i.val = lo n a := by omega
      have a2 : f j.val = hi n a := by omega
      exact ⟨a1,a2,by rwa [a1,a2]⟩
    · rintro ⟨x,y,p⟩
      rw [x,y] at p
      exact ⟨by omega,by omega,by omega,by omega,p⟩
  · simp [e]

theorem decompose (G : Graph n) (w : W n k) :
    sat w (formula G k) = true ↔ w (gate _ _) = true ∧
      (∀ i : Fin k, lit w (cut (base i) n true) = true) ∧
      ∀ i j : Fin k, ∀ a < N n k, sat w (constraints G i j a) = true := by
  change (formula G k).all (valid w) = true ↔ _
  have one (l : Lit n k) : valid w (unit l) = lit w l := by simp [valid,unit]
  simp only [formula,List.all_append,List.all_cons,List.all_nil,Bool.and_eq_true,
    and_true,one,List.all_eq_true,List.mem_map,List.mem_flatMap,List.mem_range]
  have eq : lit w (gate _ _,true) = w (gate _ _) := by simp [lit]
  rw [eq,and_assoc]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · simp [List.mem_finRange,one]
  · constructor
    · intro p i j a ha
      apply List.all_eq_true.mpr
      exact fun q hq => p q ⟨(i,j),by simp [cross_mem],a,ha,hq⟩
    · rintro p q ⟨⟨i,j⟩,_,a,ha,hq⟩
      exact List.all_eq_true.mp (p i j a ha) q hq

theorem decode (G : Graph n) (h : Panel (N n k) (K k) f)
    (s : sat (outcome3 n k f) (formula G k) = true) : HasClique G k := by
  obtain ⟨_,b,p⟩ := (decompose G _).mp s
  have core : Panel n k f := by
    constructor
    · intro i hi
      have := (cut_ok h _ _ _).mp (b ⟨i,hi⟩)
      exact of_decide_eq_true this
    · exact fun i j ij hj => h.2 i j ij (by unfold K; omega)
  refine ⟨f,core,?_⟩
  intro i j ij
  have yes := ((clauses_ok h G i j _).mp
    (p i j _ (h.1 _ (aux i j).isLt)) rfl).2.2 ij
  simpa [edge,core.1 _ i.isLt,core.1 _ j.isLt,vertex] using yes

theorem encode (G : Graph n) (pos : 0 < n) (h : Panel n k f)
    (cl : ∀ i j : Fin k, i < j → G (vertex h i) (vertex h j) = true) :
    sat (outcome3 n k (extend n k f)) (formula G k) = true := by
  have hp := ext_panel pos h
  have low (i : Fin k) : extend n k f i.val = f i.val := by simp [extend,i.isLt]
  apply (decompose G _).mpr
  refine ⟨gate_ok hp,?_,?_⟩
  · intro i
    rw [cut_ok hp]
    exact decide_eq_true (by rw [show (base i).val = i.val from rfl, low]; exact h.1 _ i.isLt)
  · intro i j a _
    apply (clauses_ok hp G i j a).mpr
    rintro rfl
    rw [low i,low j]
    obtain ⟨l,r⟩ := ext_aux h i j
    exact ⟨l.symm,r.symm,fun ij => by
      simpa [edge,h.1 _ i.isLt,h.1 _ j.isLt,vertex] using cl i j ij⟩

def success (G : Graph n) (k d : Nat) :=
  ∃ s, s.Sublist (List.range (N n k + (K k+1))) ∧
    s.length + d = N n k + (K k+1) ∧ 0 < s.length ∧
    sat (direct (votes (N n k) (K k)) s (s.length/2)) (formula G k) = true

theorem reduction (G : Graph n) (pos : 0 < n) (small : k ≤ n) {d : Nat}
    (budget : d ≤ N n k - K k) :
    success G k d ↔ d = N n k - K k ∧ HasClique G k := by
  have bound : K k ≤ N n k := by
    have a := Nat.mul_le_mul_right (k*k) (show 1 ≤ n*n from Nat.mul_pos pos pos)
    rw [Nat.one_mul] at a
    unfold N K
    omega
  constructor
  · rintro ⟨s,sub,len,_,sat3⟩
    obtain ⟨size,g,hg,eq⟩ := forced sub (by omega) ((decompose G _).mp sat3).1
    rw [show s.length/2 = K k by omega,eq] at sat3
    exact ⟨by omega,decode G hg sat3⟩
  · rintro ⟨rfl,g,hg,cl⟩
    have len : (survivors (N n k) (K k) (extend n k g)).length = 2*K k+1 := by
      simp [survivors,extras]; omega
    refine ⟨survivors (N n k) (K k) (extend n k g),?_,by omega,by omega,?_⟩
    · rw [List.range_add]
      exact (core_sub (ext_panel pos hg)).append (List.Sublist.refl _)
    · rw [show (survivors (N n k) (K k) (extend n k g)).length/2 = K k by omega]
      exact encode G pos hg cl

theorem exact_iff (G : Graph n) (pos : 0 < n) (small : k ≤ n) :
    success G k (N n k - K k) ↔ HasClique G k := by
  simpa using reduction G pos small (Nat.le_refl _)

theorem atMost_iff (G : Graph n) (pos : 0 < n) (small : k ≤ n) :
    (∃ d ≤ N n k - K k, success G k d) ↔ HasClique G k := by
  exact ⟨fun ⟨_,b,h⟩ => ((reduction G pos small b).mp h).2,
    fun h => ⟨_,Nat.le_refl _,(exact_iff G pos small).mpr h⟩⟩

theorem distance_bound (n k : Nat) :
    ∃ c, c.Sublist (List.range (N n k + (K k+1))) ∧
      N n k + (K k+1) ≤ c.length + (k+k*k+1) ∧
      ∃ l : List (Fin c.length), Arranges (restrictTo (votes (N n k) (K k)) c) l :=
  distance _ _

private theorem flat_len {α β : Type} (l : List α) (g : α → List β) (c : Nat)
    (h : ∀ x, (g x).length = c) : (l.flatMap g).length = l.length*c := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons,List.length_append,ih,h,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem clause_count (G : Graph n) (k : Nat) :
    (formula G k).length = 1+k + (k*k)*(N n k * 5) := by
  simp only [formula,List.length_append,List.length_map,List.length_finRange]
  rw [flat_len _ _ (N n k * 5) (by
    intro q
    rw [flat_len _ _ 5 (by intro a; rfl),List.length_range]), cross_length,
    List.length_finRange]
  rfl

end Aligned.Almost.Three
