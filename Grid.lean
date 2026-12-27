import Boxes

/-!
Finite grid avoidance without voting hypotheses. Slots index an even number
of axes. An unused unrestricted axis pads an odd dimension. Intervals may be
empty. The paper gives coordinate compression for binary endpoints.
-/
namespace Aligned.Almost.Grid
open Aligned.Almost.Membership Boxes Clique
variable {b n k : Nat}

abbrev Box (b : Nat) := Slot b → Nat → Prop
def Convex (p : Box b) :=
  ∀ i, ∀ {x y z : Nat}, x ≤ y → y ≤ z → p i x → p i z → p i y

def Uncovered (N : Nat) (q : List (Box b)) :=
  ∃ x : Word b, (∀ i, x i ≤ N) ∧ ∀ p ∈ q, ¬ ∀ i, p i (x i)

def Table (N : Nat) (q : List (Box b)) (B : Nat) (L : Levels b) (r : Word b) :=
  ∃ p ∈ q, ∀ i, Cell N B (dim b) (L i).val (r i) (p i)

def Binary (N : Nat) (q : List (Box b)) (B : Nat) :=
  ∃ (x : Word b) (g : Levels b → Gap b), (∀ i, x i ≤ N) ∧
    (∀ L, Legal (Table N q B L) N (g L)) ∧
    ∀ L i, Link i (x i / B^(L i).val) (g L)

theorem upper (N : Nat) (q : List (Box b)) (B : Nat) :
    Uncovered N q ↔ Binary N q B := by
  constructor
  · rintro ⟨x,hx,no⟩
    have miss (L : Levels b) : ¬ Table N q B L (code B L x) := by
      rintro ⟨p,hp,c⟩
      exact no p hp (fun i => (c i).2.1 _ (hx i) rfl)
    have e L := (missing _ _ _ (fun i => Nat.le_trans (Nat.div_le_self _ _) (hx i))).mp (miss L)
    exact ⟨x,fun L => Classical.choose (e L),hx,
      fun L => (Classical.choose_spec (e L)).1,fun L => (Classical.choose_spec (e L)).2⟩
  · rintro ⟨x,g,hx,hg,link⟩
    refine ⟨x,hx,fun p hp inside => ?_⟩
    have e i := ascend (d := dim b) (B := B) (hx i) (inside i)
    let L : Levels b := fun i => Classical.choose (e i)
    have miss := (missing (Table N q B L) N (code B L x)
      (fun i => Nat.le_trans (Nat.div_le_self _ _) (hx i))).mpr ⟨g L,hg L,link L⟩
    exact miss ⟨p,hp,fun i => Classical.choose_spec (e i)⟩

theorem bounded (N : Nat) (q : List (Box b)) (cv : ∀ p ∈ q, Convex p) :
    ∃ B, (Uncovered N q ↔ Binary N q B) ∧ 0 < B ∧ N < B^dim b ∧
      ∀ L : Levels b, Cover (Legal (Table N q B L) N)
        (q.length*(4^dim b*(N+1))*(2^dim b*(dim b*(N+1)))+1) := by
  obtain ⟨B,pos,root,size⟩ := radix N (dim b) (by unfold dim; omega)
  refine ⟨B,upper N q B,pos,root,fun L => gaps ?_ _⟩
  have main : ∀ ps : List (Box b), (∀ p ∈ ps, Convex p) →
      Cover (Table N ps B L) (ps.length*(2*B)^dim b) := by
    intro ps
    induction ps with
    | nil => exact fun _ => ⟨[],by simp,by simp [Table]⟩
    | cons p ps ih =>
      intro h
      obtain ⟨xs,hx,ok⟩ := products (fun i u => Cell N B (dim b) (L i).val u (p i))
        (2*B) (fun i => cells (h p (by simp) i) pos root (Nat.le_of_lt_succ (L i).isLt))
      obtain ⟨ys,hy,rest⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      refine ⟨xs ++ ys,?_,?_⟩
      · rw [List.length_append,List.length_cons,Nat.succ_mul]
        omega
      rintro r ⟨t,mem,c⟩
      rcases List.mem_cons.mp mem with rfl | m
      · exact List.mem_append_left _ (ok r c)
      · exact List.mem_append_right _ (rest r ⟨t,m,c⟩)
  obtain ⟨rows,len,ok⟩ := main q cv
  exact ⟨rows,Nat.le_trans len (Nat.mul_le_mul_left _ size),ok⟩

-- The other axes are free. Each prohibition fixes only two coordinates.
def axis (i : Fin k) : Slot k := (i.castSucc,false)
abbrev Index (n k : Nat) := (Fin k × Fin k) × (Fin n × Fin n)
def indices (n k : Nat) :=
  cross (cross (List.finRange k) (List.finRange k)) (cross (List.finRange n) (List.finRange n))
def forbidden (G : Clique.Graph n) (t : Index n k) : Box k :=
  fun i z => t.1.1 < t.1.2 ∧ ¬ (t.2.1 < t.2.2 ∧ G t.2.1 t.2.2 = true) ∧
    (i = axis t.1.1 → z = t.2.1.val) ∧ (i = axis t.1.2 → z = t.2.2.val)

def build (G : Clique.Graph n) (k : Nat) := (indices n k).map (forbidden G)

theorem size (G : Clique.Graph n) (k : Nat) :
    (build G k).length = (k*k)*(n*n) := by simp [build,indices,cross_length]

theorem intervals (G : Clique.Graph n) (k : Nat) : ∀ p ∈ build G k, Convex p := by
  intro p mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  intro i x y z xy yz hx hz
  refine ⟨hx.1,hx.2.1,fun e => ?_,fun e => ?_⟩
  · have := hx.2.2.1 e
    have := hz.2.2.1 e
    omega
  · have := hx.2.2.2 e
    have := hz.2.2.2 e
    omega

theorem lower (G : Clique.Graph n) (pos : 0 < n) (k : Nat) :
    HasClique G k ↔ Uncovered (n-1) (build G k) := by
  constructor
  · rintro ⟨f,hf,adj⟩
    let x : Word k := fun i => if i.1.val < k then f i.1.val else 0
    have eq (i : Fin k) : x (axis i) = f i.val := by simp [x,axis]
    refine ⟨x,?_,?_⟩
    · intro i
      unfold x
      split
      · have := hf.1 _ (by assumption : i.1.val < k)
        omega
      · omega
    intro p mem inside
    obtain ⟨⟨⟨i,j⟩,u,v⟩,_,rfl⟩ := List.mem_map.mp mem
    have a := inside (axis i)
    have ui : vertex hf i = u := Fin.ext ((eq i).symm.trans (a.2.2.1 rfl))
    have vj : vertex hf j = v := Fin.ext ((eq j).symm.trans ((inside (axis j)).2.2.2 rfl))
    apply a.2.1
    change u < v ∧ G u v = true
    rw [← ui,← vj]
    exact ⟨hf.2 i j a.1 j.isLt,adj i j a.1⟩
  · rintro ⟨x,hx,no⟩
    let f := fun t : Nat => if h : t < k then x (axis ⟨t,h⟩) else 0
    have eq (i : Fin k) : f i.val = x (axis i) := by simp [f]
    have bound (i : Nat) (h : i < k) : f i < n := by
      rw [eq ⟨i,h⟩]
      have := hx (axis ⟨i,h⟩)
      omega
    let u := fun i : Fin k => (⟨f i.val,bound i.val i.isLt⟩ : Fin n)
    have pair (i j : Fin k) (lt : i < j) : u i < u j ∧ G (u i) (u j) = true := by
      apply Classical.byContradiction
      intro bad
      let t : Index n k := ((i,j),u i,u j)
      have mem : t ∈ indices n k := by simp [indices,cross_mem,t]
      apply no _ (List.mem_map.mpr ⟨t,mem,rfl⟩)
      intro a
      exact ⟨lt,bad,fun e => by rw [e]; exact (eq i).symm,
        fun e => by rw [e]; exact (eq j).symm⟩
    exact ⟨f,⟨bound,fun i j ij hj => (pair ⟨i,by omega⟩ ⟨j,hj⟩ ij).1⟩,
      fun i j lt => (pair i j lt).2⟩

end Aligned.Almost.Grid
