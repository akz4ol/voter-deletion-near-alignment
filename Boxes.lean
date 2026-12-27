import Circuits

namespace Aligned.Almost.Boxes
open Aligned.Almost.Membership General FixedWidth
variable {b k : Nat}

-- A failed clause is a product of convex sets of skips.
def bad (a : Case k) (p : List (Fin k × Bool)) (i : Slot b) (z : Nat) :=
  ∀ l ∈ p, useSlot a.core b a.s l.1 = i → literal a.core a.size a.s l z ≠ true

theorem failure (a : Case k) (p : List (Fin k × Bool)) (x : Slot b → Nat) :
    (∀ i, bad a p i (x i)) ↔
      ¬ (p.any fun l => predicted a.core a.size a.s x l.1 == l.2) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro h ⟨l,mem,yes⟩
    exact h _ l mem rfl yes
  · exact fun h _ l mem eq yes => h ⟨l,mem,by subst_vars; exact yes⟩

theorem convex (a : Case k) (p : List (Fin k × Bool)) (i : Slot b)
    {x y z : Nat} (xy : x ≤ y) (yz : y ≤ z)
    (hx : bad a p i x) (hz : bad a p i z) : bad a p i y := by
  intro l mem eq yes
  have lo := hx l mem eq
  have hi := hz l mem eq
  unfold literal bit Two.read at lo hi yes
  generalize Two.translate _ _ _ _ _ = r at lo hi yes
  rcases r with ⟨_|⟨j,u⟩,s⟩
  · exact lo yes
  · by_cases h : j+y < u
    · apply lo
      simpa [h,show j+x < u by omega] using yes
    · apply hi
      simpa [h,show ¬j+z < u by omega] using yes

def dim (b : Nat) := 2*(b+1)
abbrev Levels (b : Nat) := Slot b → Fin (dim b+1)
abbrev Word (b : Nat) := Slot b → Nat
def code (B : Nat) (L : Levels b) (x : Word b) : Word b := fun i => x i / B^(L i).val

-- A canonical cell is full but has no full parent, except at the root.
def Full (N B j u : Nat) (P : Nat → Prop) :=
  ∀ z, z ≤ N → z / B^j = u → P z
def Cell (N B d j u : Nat) (P : Nat → Prop) :=
  (∃ z, z ≤ N ∧ z / B^j = u) ∧ Full N B j u P ∧
    (j = d ∨ ¬ Full N B (j+1) (u/B) P)

theorem ascend {N B d x : Nat} {P : Nat → Prop} (le : x ≤ N) (yes : P x) :
    ∃ j : Fin (d+1), Cell N B d j.val (x / B^j.val) P := by
  classical
  suffices ∀ t j : Nat, j+t = d → Full N B j (x/B^j) P →
      ∃ r : Fin (d+1), Cell N B d r.val (x / B^r.val) P by
    apply this d 0 (by omega)
    intro z _ eq
    simp at eq
    exact eq ▸ yes
  intro t
  induction t with
  | zero =>
    intro j eq full
    exact ⟨⟨j,by omega⟩,⟨x,le,rfl⟩,full,Or.inl eq⟩
  | succ t ih =>
    intro j eq full
    by_cases h : Full N B (j+1) (x/B^(j+1)) P
    · exact ih (j+1) (by omega) h
    · refine ⟨⟨j,by omega⟩,⟨x,le,rfl⟩,full,Or.inr ?_⟩
      simpa [Nat.div_div_eq_div_mul,Nat.pow_succ] using h

-- Three distinct parents are impossible. Every point in the middle one
-- lies between witnesses in the outer two, so the middle parent is full.
theorem two_parents {N B d j u v w : Nat} {P : Nat → Prop}
    (cv : ∀ {x y z}, x ≤ y → y ≤ z → P x → P z → P y)
    (lt : j < d) (hu : Cell N B d j u P) (hv : Cell N B d j v P)
    (hw : Cell N B d j w P) (uv : u/B < v/B) (vw : v/B < w/B) : False := by
  obtain ⟨x,hx,ex⟩ := hu.1
  obtain ⟨z,hz,ez⟩ := hw.1
  apply hv.2.2.resolve_left (by omega)
  intro y _ ey
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul] at ey
  refine cv ?_ ?_ (hu.2.1 x hx ex) (hw.2.1 z hz ez)
  · apply Nat.le_of_not_gt
    intro h
    have : y/B^j/B ≤ x/B^j/B := Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_of_lt h))
    rw [ey,ex] at this
    omega
  · apply Nat.le_of_not_gt
    intro h
    have : z/B^j/B ≤ y/B^j/B := Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_of_lt h))
    rw [ez,ey] at this
    omega

def Record (a : Case k) (q : CNF (Fin k)) (B : Nat) (L : Levels b) (r : Word b) :=
  ∃ p ∈ q, ∀ i, Cell a.size B (dim b) (L i).val (r i) (bad a p i)

theorem avoid (a : Case k) (q : CNF (Fin k)) (B : Nat) (x : Word b)
    (hx : ∀ i, x i ≤ a.size) :
    sat q (predicted a.core a.size a.s x) = true ↔
    ∀ L : Levels b, ¬ Record a q B L (code B L x) := by
  rw [sat,List.all_eq_true]
  constructor
  · rintro h L ⟨p,mem,cells⟩
    exact (failure a p x).mp (fun i => (cells i).2.1 _ (hx i) rfl) (h p mem)
  · intro h p mem
    apply Classical.byContradiction
    intro no
    have allBad := (failure a p x).mpr no
    have e i := ascend (d := dim b) (B := B) (hx i) (allBad i)
    exact h (fun i => Classical.choose (e i)) ⟨p,mem,fun i => Classical.choose_spec (e i)⟩

-- A missing trie edge. The subset U of coordinates already matched
-- can be represented by a bit mask. None handles an empty table.
abbrev Gap (b : Nat) := Option (Word b × (Slot b → Prop) × Slot b × Nat)
def Legal (R : Word b → Prop) (N : Nat) : Gap b → Prop
  | none => ∀ r, ¬ R r
  | some (r,U,i,z) => R r ∧ z ≤ N ∧
    ¬ ∃ t, R t ∧ (∀ j, U j → t j = r j) ∧ t i = z

def Link (j : Slot b) (y : Nat) : Gap b → Prop
  | none => True
  | some (r,U,i,z) => (U j → y = r j) ∧ (i = j → y = z)

theorem missing (R : Word b → Prop) (N : Nat) (y : Word b) (hy : ∀ i, y i ≤ N) :
    ¬ R y ↔ ∃ g, Legal R N g ∧ ∀ j, Link j (y j) g := by
  classical
  constructor
  · intro no
    by_cases ex : ∃ r, R r
    · suffices ∀ l : List (Slot b), (∃ r, R r ∧ ∀ j ∈ l, y j = r j) ∨
          ∃ g, Legal R N g ∧ ∀ j, Link j (y j) g by
        rcases this (slots b) with ⟨r,hr,eq⟩ | yes
        · exact False.elim (no ((funext fun j => eq j (in_slots j) : y = r) ▸ hr))
        · exact yes
      intro l
      induction l with
      | nil =>
        obtain ⟨r,hr⟩ := ex
        exact Or.inl ⟨r,hr,by simp⟩
      | cons i l ih =>
        rcases ih with ⟨r,hr,eq⟩ | yes
        · by_cases h : ∃ t, R t ∧ (∀ j ∈ l, t j = r j) ∧ t i = y i
          · obtain ⟨t,ht,e,f⟩ := h
            left
            refine ⟨t,ht,?_⟩
            intro j hj
            rcases List.mem_cons.mp hj with rfl | m
            · exact f.symm
            · exact (eq j m).trans (e j m).symm
          · exact Or.inr ⟨some (r,(· ∈ l),i,y i),⟨hr,hy i,h⟩,fun j =>
              ⟨eq j,fun e => congrArg y e.symm⟩⟩
        · exact Or.inr yes
    · exact ⟨none,fun r h => ex ⟨r,h⟩,fun _ => trivial⟩
  · rintro ⟨_|⟨r,U,i,z⟩,legal,links⟩ h
    · exact legal y h
    · exact legal.2.2 ⟨y,h,fun j => (links j).1,(links i).2 rfl⟩

-- A binary constraint instance per scenario. Use disjoint components
-- and forbid cross-scenario edges between any two colors.
def CSP (a : Case k) (q : CNF (Fin k)) (b B : Nat) :=
  ∃ (x : Word b) (g : Levels b → Gap b),
    (∀ i, x i ≤ a.size-a.s.m) ∧ Fits a.s.m a.s.t x ∧
    (∀ L, Legal (Record a q B L) a.size (g L)) ∧
    ∀ L i, Link i (x i / B^(L i).val) (g L)

theorem component (a : Case k) (q : CNF (Fin k)) (b B : Nat) :
    (∃ x : Word b, Good (sat q) a x) ↔ CSP a q b B := by
  constructor
  · rintro ⟨x,hx,fit,yes⟩
    have bound i := Nat.le_trans (hx i) (Nat.sub_le _ _)
    have no := (avoid a q B x bound).mp yes
    have e L := (missing _ _ _ (fun i => Nat.le_trans (Nat.div_le_self _ _) (bound i))).mp (no L)
    exact ⟨x,fun L => Classical.choose (e L),hx,fit,
      fun L => (Classical.choose_spec (e L)).1,fun L => (Classical.choose_spec (e L)).2⟩
  · rintro ⟨x,g,hx,fit,legal,link⟩
    have bound i := Nat.le_trans (hx i) (Nat.sub_le _ _)
    refine ⟨x,hx,fit,(avoid a q B x bound).mpr fun L => ?_⟩
    exact (missing _ _ _ (fun i => Nat.le_trans (Nat.div_le_self _ _) (bound i))).mpr
      ⟨g L,legal L,link L⟩

theorem upper (v : Fin k → Nat → Bool) (n b : Nat) (q : CNF (Fin k))
    (allow : Nat → Bool) (base : Case k → Nat) :
    FixedWidth.Win v n b q allow ↔ ∃ a ∈ instances v n b allow, CSP a q b (base a) := by
  change General.Win v n b (sat q) allow ↔ _
  rw [characterize]
  exact exists_congr fun a => and_congr_right fun _ => component a q b (base a)
end Aligned.Almost.Boxes

namespace Aligned.Almost.Boxes
open Aligned.Almost.Membership General FixedWidth Clique
variable {b k : Nat}

theorem radix (N d : Nat) (pos : 0 < d) :
    ∃ B, 0 < B ∧ N < B^d ∧ (2*B)^d ≤ 4^d*(N+1) := by
  have aux (u : Nat) (gt : N < u^d) : ∃ B, N < B^d ∧ (B-1)^d ≤ N := by
    induction u with
    | zero => simp [Nat.zero_pow pos] at gt
    | succ u ih =>
      by_cases h : N < u^d
      · exact ih h
      · exact ⟨u+1,gt,by simpa using Nat.le_of_not_gt h⟩
  obtain ⟨B,gt,le⟩ := aux (N+1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_pow pos))
  have pb : B > 0 := by
    cases B
    · simp [Nat.zero_pow pos] at gt
    · omega
  refine ⟨B,pb,gt,?_⟩
  have h : (max 1 (B-1))^d ≤ N+1 := by
    by_cases e : B-1 ≤ 1
    · simp [Nat.max_eq_left e]
    · rw [Nat.max_eq_right (by omega)]
      omega
  apply Nat.le_trans (Nat.pow_le_pow_left (show 2*B ≤ 4*max 1 (B-1) by omega) d)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ h

def Cover {α : Type} (P : α → Prop) (m : Nat) :=
  ∃ xs : List α, xs.length ≤ m ∧ ∀ u, P u → u ∈ xs

theorem cells {N B d j : Nat} {P : Nat → Prop}
    (cv : ∀ {x y z}, x ≤ y → y ≤ z → P x → P z → P y)
    (pos : 0 < B) (root : N < B^d) (le : j ≤ d) :
    Cover (fun u => Cell N B d j u P) (2*B) := by
  classical
  by_cases h : j = d
  · subst j
    refine ⟨[0],by simp; omega,?_⟩
    rintro u ⟨⟨z,hz,rfl⟩,_⟩
    simp [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hz root)]
  let C := fun u => Cell N B d j u P
  suffices ∃ a c : Nat, ∀ u, C u → u/B = a ∨ u/B = c by
    obtain ⟨a,c,ok⟩ := this
    refine ⟨(cross [a,c] (List.range B)).map (fun t => B*t.1+t.2),
      by simp [cross_length],?_⟩
    intro u hu
    exact List.mem_map.mpr ⟨(u/B,u%B),(cross_mem ..).mpr
      ⟨by simpa using ok u hu,List.mem_range.mpr (Nat.mod_lt _ pos)⟩,Nat.div_add_mod _ _⟩
  by_cases pair : ∃ u v, C u ∧ C v ∧ u/B < v/B
  · obtain ⟨u,v,hu,hv,uv⟩ := pair
    refine ⟨u/B,v/B,fun w hw => ?_⟩
    have a := two_parents cv (by omega : j < d) hw hu hv
    have c := two_parents cv (by omega : j < d) hu hw hv
    have e := two_parents cv (by omega : j < d) hu hv hw
    have left : ¬ w/B < u/B := fun lt => a lt uv
    have right : ¬ v/B < w/B := e uv
    by_cases m : u/B < w/B
    · have mid : ¬ w/B < v/B := c m
      omega
    · omega
  · by_cases ex : ∃ u, C u
    · obtain ⟨u,hu⟩ := ex
      refine ⟨u/B,u/B,fun v hv => Or.inl (Nat.le_antisymm ?_ ?_)⟩
      · exact Nat.le_of_not_gt fun lt => pair ⟨u,v,hu,hv,lt⟩
      · exact Nat.le_of_not_gt fun lt => pair ⟨v,u,hv,hu,lt⟩
    · exact ⟨0,0,fun u hu => False.elim (ex ⟨u,hu⟩)⟩

theorem slot_size (b : Nat) : (slots b).length = dim b := by
  simp [slots,cross_length,dim,Nat.mul_comm]

theorem products {α : Type} [Inhabited α] (P : Slot b → α → Prop) (m : Nat)
    (h : ∀ i, Cover (P i) m) : Cover (fun r : Slot b → α => ∀ i, P i (r i)) (m^dim b) := by
  let l i := Classical.choose (h i)
  have spec i : (l i).length ≤ m ∧ ∀ u, P i u → u ∈ l i := Classical.choose_spec (h i)
  suffices ∀ s : List (Slot b), ∃ xs : List (Slot b → α), xs.length ≤ m^s.length ∧
      ∀ r : Slot b → α, (∀ i, P i (r i)) → ∃ y ∈ xs, ∀ i ∈ s, y i = r i by
    obtain ⟨xs,size,ok⟩ := this (slots b)
    rw [slot_size] at size
    refine ⟨xs,size,fun r hr => ?_⟩
    obtain ⟨y,mem,eq⟩ := ok r hr
    exact (funext fun i => eq i (in_slots i) : y = r) ▸ mem
  intro s
  induction s with
  | nil => exact ⟨[default],by simp,fun r _ => ⟨default,by simp,by simp⟩⟩
  | cons i s ih =>
    obtain ⟨xs,size,ok⟩ := ih
    refine ⟨(cross xs (l i)).map (fun e j => if j = i then e.2 else e.1 j),?_,?_⟩
    · rw [List.length_map,cross_length,List.length_cons,Nat.pow_succ]
      exact Nat.mul_le_mul size (spec i).1
    intro r hr
    obtain ⟨y,mem,eq⟩ := ok r hr
    refine ⟨_,List.mem_map.mpr ⟨(y,r i),(cross_mem ..).mpr ⟨mem,(spec i).2 _ (hr i)⟩,rfl⟩,?_⟩
    intro j hj
    by_cases e : j = i
    · simp [e]
    · simp [e,eq j ((List.mem_cons.mp hj).resolve_left e)]

theorem tables (a : Case k) (q : CNF (Fin k)) (B : Nat) (pos : 0 < B)
    (root : a.size < B^dim b) (L : Levels b) :
    Cover (Record a q B L) (q.length*(2*B)^dim b) := by
  have h (p : List (Fin k × Bool)) := products
    (fun i u => Cell a.size B (dim b) (L i).val u (bad a p i)) (2*B)
    (fun i => cells (fun xy yz => convex a p i xy yz) pos root (Nat.le_of_lt_succ (L i).isLt))
  refine ⟨q.flatMap (fun p => Classical.choose (h p)),flat_bound q (fun p => Classical.choose (h p)) ((2*B)^dim b)
    (fun p => (Classical.choose_spec (h p)).1),?_⟩
  rintro r ⟨p,mem,ok⟩
  exact List.mem_flatMap.mpr ⟨p,mem,(Classical.choose_spec (h p)).2 r ok⟩

theorem gaps {R : Word b → Prop} {m : Nat} (h : Cover R m) (N : Nat) :
    Cover (Legal R N) (m*(2^dim b*(dim b*(N+1)))+1) := by
  obtain ⟨rows,hr,ok⟩ := h
  have masks : Cover (fun _ : Slot b → Prop => True) (2^dim b) := by
    have h := products (b := b) (fun _ (_ : Prop) => True) 2 (by
      intro i
      refine ⟨[False,True],by simp,fun u _ => ?_⟩
      by_cases hu : u <;> simp [hu])
    simpa using h
  obtain ⟨us,hu,allU⟩ := masks
  refine ⟨none :: (cross rows (cross us (cross (slots b) (List.range (N+1))))).map some,?_,?_⟩
  · simp only [List.length_cons,List.length_map,cross_length,slot_size,List.length_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hu)) _
  rintro (_|⟨r,U,i,z⟩) e
  · simp
  · exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨_,(cross_mem ..).mpr
      ⟨ok r e.1,(cross_mem ..).mpr ⟨allU U trivial,(cross_mem ..).mpr
        ⟨in_slots i,List.mem_range.mpr (Nat.lt_succ_of_le e.2.1)⟩⟩⟩,rfl⟩))

theorem colors (b : Nat) :
    Cover (fun _ : Levels b => True) ((dim b+1)^dim b) := by
  have h := products (b := b) (fun _ (_ : Fin (dim b+1)) => True) (dim b+1)
    (fun _ => ⟨List.finRange _,by simp,fun u _ => List.mem_finRange u⟩)
  simpa using h

theorem domains (a : Case k) (q : CNF (Fin k)) (b : Nat) :
    ∃ B, 0 < B ∧ a.size < B^dim b ∧ ∀ L : Levels b,
      Cover (Legal (Record a q B L) a.size)
        (q.length*(4^dim b*(a.size+1))*(2^dim b*(dim b*(a.size+1)))+1) := by
  obtain ⟨B,pos,root,size⟩ := radix a.size (dim b) (by unfold dim; omega)
  refine ⟨B,pos,root,fun L => gaps ?_ _⟩
  obtain ⟨rows,len,ok⟩ := tables a q B pos root L
  exact ⟨rows,Nat.le_trans len (Nat.mul_le_mul_left _ size),ok⟩
end Aligned.Almost.Boxes
