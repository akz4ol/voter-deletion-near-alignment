import Dichotomy

namespace Aligned.Almost.General
open Aligned.Almost.Membership
variable {n k b : Nat}

def Win (v : Fin k → Nat → Bool) (n b : Nat) (q : (Fin k → Bool) → Bool)
    (allow : Nat → Bool) :=
  HasCore v n b ∧ ∃ u, u.Sublist (List.range n) ∧ 0 < u.length ∧
    allow (n-u.length) = true ∧ q (direct v u (u.length/2)) = true

structure Case (k : Nat) where
  core : Fin k → Nat → Bool
  size : Nat
  s : Scenario (Fin k)

def instances (v : Fin k → Nat → Bool) (n b : Nat) (allow : Nat → Bool) : List (Case k) :=
  match Two.findCore v n b with
  | none => []
  | some (c,e) =>
    (casesFor c.length (e.map fun i x => v x i) allow (· / 2)).map
      fun s => ⟨restrictTo v c,c.length,s⟩

def Good (q : (Fin k → Bool) → Bool) (a : Case k) (x : Slot b → Nat) :=
  (∀ i, x i ≤ a.size-a.s.m) ∧ Fits a.s.m a.s.t x ∧
  q (predicted a.core a.size a.s x) = true

theorem characterize (v : Fin k → Nat → Bool) (n b : Nat) (q : (Fin k → Bool) → Bool)
    (allow : Nat → Bool) :
    Win v n b q allow ↔ ∃ a ∈ instances v n b allow, ∃ x : Slot b → Nat, Good q a x := by
  symm
  unfold Win instances
  cases h : Two.findCore v n b with
  | none =>
    simp [(Two.none_iff v).mp h,HasCore] at *
  | some z =>
    obtain ⟨c,e⟩ := z
    have hc : HasCore v n b := by
      apply Classical.byContradiction
      intro bad
      have := (Two.none_iff (n := n) (b := b) v).mpr bad
      rw [h] at this
      contradiction
    obtain ⟨perm,bound,ord⟩ := Two.found v h
    let E := e.map fun i x => v x i
    let C := restrictTo v c
    have step (s : Scenario (Fin k)) (le : s.m ≤ c.length) (he : s.kept.length ≤ b) :
        (∃ x : Slot b → Nat, Good q ⟨C,c.length,s⟩ x) ↔
        ∃ f, Panel c.length s.m f ∧ q (result C s.m s.t s.kept f) = true := by
      constructor
      · rintro ⟨x,hx,fit,yes⟩
        obtain ⟨hf,eq⟩ := realize le hx fit
        exact ⟨_,hf,by rwa [← predicted_ok C ord s he x hf (fun i _ => eq i)]⟩
      · rintro ⟨f,hf,yes⟩
        obtain ⟨x,hx,fit,eq⟩ := extract hf s.t b
        exact ⟨x,hx,fit,by rwa [← predicted_ok C ord s he x hf eq] at yes⟩
    have hb : E.length ≤ b := by simpa [E] using bound
    apply Iff.trans (b := ∃ d, allow d = true ∧ d ∈ deletionCounts C q c.length E (· / 2))
    · simp only [casesFor,List.mem_flatMap,List.mem_filter,List.mem_range,
        List.mem_map,decide_eq_true_eq,deletionCounts,feasible,List.any_eq_true,Bool.and_eq_true]
      constructor
      · rintro ⟨_,⟨s,⟨d,⟨lt,ok⟩,kept,⟨mem,small,le⟩,rfl⟩,rfl⟩,cert⟩
        refine ⟨d,ok,lt,kept,mem,⟨small,le⟩,?_⟩
        rw [fixed_iff C q ord le]
        exact (step _ le (Nat.le_trans (choices_spec.mp mem).length_le hb)).mp cert
      · rintro ⟨d,ok,lt,kept,mem,⟨small,le⟩,good⟩
        refine ⟨_,⟨⟨_,(c.length+E.length-d)/2,kept⟩,⟨d,⟨lt,ok⟩,kept,⟨mem,small,le⟩,rfl⟩,rfl⟩,?_⟩
        exact (step _ le (Nat.le_trans (choices_spec.mp mem).length_le hb)).mpr
          ((fixed_iff C q ord le kept).mp good)
    constructor
    · rintro ⟨d,ok,mem⟩
      obtain ⟨lt,u,sub,size,good⟩ := (split_counts_iff v perm ord d).mp mem
      exact ⟨hc,u,sub,by omega,by rwa [show n-u.length = d by omega],good⟩
    · rintro ⟨_,u,sub,pos,ok,good⟩
      have := sub.length_le
      rw [List.length_range] at this
      exact ⟨_,ok,(split_counts_iff v perm ord _).mpr ⟨by omega,u,sub,by omega,good⟩⟩

-- Each NAND gate addresses the current register list, newest result first.
abbrev Program := List (Nat × Nat)
def run (p : Program) (xs : List Bool) :=
  (p.foldl (fun w g => (!(w.getD g.1 false && w.getD g.2 false)) :: w) xs).headD false
def eval (p : Program) (w : Fin k → Bool) := run p ((List.finRange k).map w)

inductive Expr (α : Type)
  | input (a : α)
  | neg (x : Expr α)
  | all (xs : List (Expr α))
  | any (xs : List (Expr α))
  | call (p : Program) (xs : List (Expr α))

variable {α : Type}
def read (w : α → Bool) : Expr α → Bool
  | .input a => w a
  | .neg x => !(read w x)
  | .all xs => (xs.map (read w)).all id
  | .any xs => (xs.map (read w)).any id
  | .call p xs => run p (xs.map (read w))

open Expr Clique

-- A sorted support of size k is the exact-weight assignment.
def Weighted (n k : Nat) (p : Program) :=
  ∃ f, ∃ h : Panel n k f, eval p (fun u => (List.finRange k).any fun i => vertex h i == u) = true

def decode (k : Nat) (u : Fin n) : Expr (Issue n k) :=
  any ((List.finRange k).map fun i =>
    all [input (probe i ⟨u.val+1,by omega⟩),neg (input (probe i ⟨u.val,by omega⟩))])

def encode (n k : Nat) (p : Program) : Expr (Issue n k) :=
  all [input (gate n k),call p ((List.finRange n).map (decode k))]

theorem decode_ok {f : Nat → Nat} (h : Panel n k f) (u : Fin n) :
    read (direct (votes n k) (survivors n k f) k) (decode k u) =
      (List.finRange k).any fun i => vertex h i == u := by
  simp only [decode,read,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    List.all_cons,List.all_nil,id_eq,probe_correct h]
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,by omega⟩,fun ⟨i,hi⟩ => ⟨i,by omega⟩⟩

theorem lower (p : Program) (small : k ≤ n) (mode : Bool) :
    Weighted n k p ↔ Win (votes n k) (n+(k+1)) (k+1)
      (fun w => read w (encode n k p)) (permitted mode (n-k)) := by
  simp only [encode,read,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,
    Bool.and_true,Bool.and_eq_true,List.map_map,Function.comp_def,Win]
  constructor
  · rintro ⟨f,hf,yes⟩
    have len : (survivors n k f).length = 2*k+1 := by simp [survivors,extras]; omega
    refine ⟨distance n k,survivors n k f,?_,by omega,?_,?_,?_⟩
    · rw [List.range_add]
      exact (core_sub hf).append (List.Sublist.refl _)
    · cases mode <;> simp [permitted] <;> omega
    · rw [show (survivors n k f).length / 2 = k by omega,direct,survivors,
        gate_count (core_sub hf) (List.Sublist.refl _)]
      simp [extras]
    · simp only [show (survivors n k f).length / 2 = k by omega,decode_ok hf]
      exact yes
  · rintro ⟨_,u,sub,_,ok,g,yes⟩
    have large : 2*k+1 ≤ u.length := by cases mode <;> simp [permitted] at ok <;> omega
    obtain ⟨len,f,hf,eq⟩ := forced sub large g
    rw [show u.length / 2 = k by omega,eq] at yes
    simp only [decode_ok hf] at yes
    exact ⟨f,hf,yes⟩

abbrev Pin (b : Nat) := Slot b × Nat
def chooseBit (i : Slot b) (d : Nat) (test : Nat → Bool) : Expr (Pin b) :=
  any (((List.range (d+1)).filter test).map fun z => input (i,z))

def valid (b m t d : Nat) : Expr (Pin b) :=
  all ((slots b).map fun i => all [
    chooseBit i d (fun _ => true),
    all ((slots b).map fun j => all ((List.range (d+1)).map fun z =>
      any [neg (input (i,z)), neg (chooseBit j d fun y =>
        decide (rank m t i ≤ rank m t j ∧ y < z))]))])

def compileCase (b : Nat) (p : Program) (a : Case k) : Expr (Pin b) :=
  all [valid b a.s.m a.s.t (a.size-a.s.m),
    call p ((List.finRange k).map fun u =>
      chooseBit (useSlot a.core b a.s u) (a.size-a.s.m)
        (bit a.size a.s.m a.s.t (a.s.kept.countP fun v => v u) (a.core u)))]

theorem choose_iff (w : Pin b → Bool) (i : Slot b) (d : Nat) (test : Nat → Bool) :
    read w (chooseBit i d test) = true ↔ ∃ z, z ≤ d ∧ test z = true ∧ w (i,z) = true := by
  simp [chooseBit,read,Nat.lt_succ_iff]

theorem valid_iff (w : Pin b → Bool) (m t d : Nat) :
    read w (valid b m t d) = true ↔
    (∀ i, ∃ z, z ≤ d ∧ w (i,z) = true) ∧
    ∀ i j z y, z ≤ d → y ≤ d → w (i,z) = true → w (j,y) = true →
      rank m t i ≤ rank m t j → z ≤ y := by
  simp [-Prod.forall,valid,read,in_slots,Nat.lt_succ_iff,← Bool.not_eq_true,choose_iff]
  constructor
  · intro h
    refine ⟨fun i => (h i).1,fun i j z y hz hy wz wy le => ?_⟩
    exact Nat.le_of_not_gt fun lt => ((h i).2 j z hz |>.resolve_left (fun h => h wz)) y hy le lt wy
  · rintro ⟨h,p⟩ i
    refine ⟨h i,fun j z hz => ?_⟩
    by_cases wz : w (i,z) = true
    · exact Or.inr fun y hy le lt wy => Nat.not_lt_of_le (p i j z y hz hy wz wy le) lt
    · exact Or.inl wz

def circuit (b : Nat) (p : Program) (cs : List (Case k)) :=
  any (cs.map (compileCase b p))

theorem instance_bounds (v : Fin k → Nat → Bool) (n b : Nat) (allow : Nat → Bool) :
    (instances v n b allow).length ≤ n*2^b ∧ ∀ a ∈ instances v n b allow, a.size ≤ n := by
  unfold instances
  split
  · simp
  · rename_i c e found
    obtain ⟨perm,le,_⟩ := Two.found v found
    have total := perm.length_eq
    simp only [List.length_append,List.length_range] at total
    constructor
    · rw [List.length_map]
      apply Nat.le_trans (case_bound _ _ _ _)
      simp only [List.length_map,total]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)
    · intro a mem
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
      exact show c.length ≤ n by omega

def ExactSAT (q : Expr (Pin b)) (n d : Nat) :=
  ∃ l : List (Pin b), l.Nodup ∧ l.length = d ∧ (∀ u ∈ l, u.2 ≤ n) ∧
    read (fun u => decide (u ∈ l)) q = true

theorem case_ok (p : Program) (a : Case k) (w : Pin b → Bool) (x : Slot b → Nat)
    (hx : ∀ i, x i ≤ a.size-a.s.m)
    (hw : ∀ i z, z ≤ a.size-a.s.m → (w (i,z) = true ↔ x i = z)) :
    read w (compileCase b p a) = true ↔ Good (eval p) a x := by
  have cert (i : Slot b) (test : Nat → Bool) :
      read w (chooseBit i (a.size-a.s.m) test) = test (x i) := by
    apply Bool.eq_iff_iff.mpr
    rw [choose_iff]
    constructor
    · rintro ⟨z,hz,yes,win⟩
      rwa [(hw _ _ hz).mp win]
    · exact fun h => ⟨_,hx i,h,(hw _ _ (hx i)).mpr rfl⟩
  simp only [compileCase,read,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id_eq,
    Bool.and_true,Bool.and_eq_true,List.map_map,Function.comp_def,cert,valid_iff]
  constructor
  · rintro ⟨⟨_,fit⟩,yes⟩
    exact ⟨hx,fun i j => fit i j _ _ (hx i) (hx j) ((hw _ _ (hx i)).mpr rfl)
      ((hw _ _ (hx j)).mpr rfl),yes⟩
  · rintro ⟨_,fit,yes⟩
    refine ⟨⟨fun i => ⟨_,hx i,(hw _ _ (hx i)).mpr rfl⟩,?_⟩,yes⟩
    intro i j z y hz hy wz wy
    rw [← (hw _ _ hz).mp wz,← (hw _ _ hy).mp wy]
    exact fit i j

theorem upper (v : Fin k → Nat → Bool) (n b : Nat) (p : Program) (allow : Nat → Bool) :
    Win v n b (eval p) allow ↔ ExactSAT (circuit b p (instances v n b allow)) n (2*(b+1)) := by
  rw [characterize]
  simp only [ExactSAT,circuit,read,List.map_map,Function.comp_def,List.any_map,id_eq]
  constructor
  · rintro ⟨a,ma,x,h⟩
    let l := (slots b).map fun i => (i,x i)
    refine ⟨l,nodup_map _ (fun _ _ eq => congrArg Prod.fst eq)
      (nodup_cross (List.nodup_finRange _) (by decide)),?_,?_,List.any_eq_true.mpr ⟨a,ma,?_⟩⟩
    · simp [l,slots,cross_length,Nat.mul_comm]
    · intro u mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact Nat.le_trans (h.1 i) (Nat.le_trans (Nat.sub_le _ _) ((instance_bounds v n b allow).2 a ma))
    · apply (case_ok p a _ x h.1 ?_).mpr h
      intro i z _
      simp [l,-Prod.exists,in_slots]
  · rintro ⟨l,_,_,_,yes⟩
    obtain ⟨a,ma,ok⟩ := List.any_eq_true.mp yes
    suffices ∀ w : Pin b → Bool, read w (compileCase b p a) = true → ∃ a ∈ instances v n b allow, ∃ x : Slot b → Nat, Good (eval p) a x from this _ ok
    intro w ok
    have good : read w (valid b a.s.m a.s.t (a.size-a.s.m)) = true := by
      simp only [compileCase,read,List.map_cons,List.all_cons,id_eq,Bool.and_eq_true] at ok
      exact ok.1
    obtain ⟨ex,fit⟩ := (valid_iff ..).mp good
    let x := fun i => Classical.choose (ex i)
    have h i : x i ≤ a.size-a.s.m ∧ w (i,x i) = true := Classical.choose_spec (ex i)
    refine ⟨a,ma,x,(case_ok p a w x (fun i => (h i).1) ?_).mp ok⟩
    intro i z hz
    constructor
    · intro wz
      exact Nat.le_antisymm (fit i i _ _ (h i).1 hz (h i).2 wz (Nat.le_refl _))
        (fit i i _ _ hz (h i).1 wz (h i).2 (Nat.le_refl _))
    · rintro rfl
      exact (h i).2
end Aligned.Almost.General
