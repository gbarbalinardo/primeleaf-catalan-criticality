namespace PrimeLeaf2

/-!
# Basic: Planar Binary Trees, External Path Length (IPL), Mirror Involution,
Binomial Coefficients, and Exact Catalan Identities

Core combinatorial definitions and complete machine-checked foundational identities for
Paper 2 (*Catalan Criticality in the Prime-Leaf Tree Gas*).
-/

/-! ## Section 1: Planar Binary Trees (`PTree`) -/

/-- A planar binary tree with natural-number (prime) leaves. -/
inductive PTree where
  | leaf (p : Nat) : PTree
  | node (l r : PTree) : PTree
  deriving DecidableEq, Repr, Inhabited

/-- Coarse-graining map `π : T → ℕ` (multiplicative shadow of leaves). -/
def PTree.val : PTree → Nat
  | .leaf p => p
  | .node l r => l.val * r.val

/-- Number of leaves `Ω(τ)` of a planar binary tree. -/
def PTree.leaves : PTree → Nat
  | .leaf _ => 1
  | .node l r => l.leaves + r.leaves

/-- Number of internal binary coalescence vertices of a planar binary tree. -/
def PTree.internals : PTree → Nat
  | .leaf _ => 0
  | .node l r => 1 + l.internals + r.internals

/-- Forgetful map `π_W : T → W` reading leaves left-to-right. -/
def PTree.leafWord : PTree → List Nat
  | .leaf p => [p]
  | .node l r => l.leafWord ++ r.leafWord

/-- Product of a word of natural numbers. -/
def wordProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * wordProd ps

theorem wordProd_append (u v : List Nat) :
    wordProd (u ++ v) = wordProd u * wordProd v := by
  induction u with
  | nil => simp [wordProd]
  | cons p ps ih => simp [wordProd, ih, Nat.mul_assoc]

theorem PTree.leaves_pos (t : PTree) : 0 < t.leaves := by
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | node l _ ihl _ =>
    simp only [PTree.leaves]
    omega

/-- Euler relation for full binary trees: `internals(τ) + 1 = leaves(τ)`. -/
theorem PTree.internals_add_one (t : PTree) : t.internals + 1 = t.leaves := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [PTree.internals, PTree.leaves]
    omega

theorem PTree.val_eq_wordProd (t : PTree) : t.val = wordProd t.leafWord := by
  induction t with
  | leaf p => simp [PTree.val, PTree.leafWord, wordProd]
  | node l r ihl ihr => simp [PTree.val, PTree.leafWord, wordProd_append, ihl, ihr]

theorem PTree.leafWord_length (t : PTree) : t.leafWord.length = t.leaves := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [PTree.leafWord, PTree.leaves, ihl, ihr]

theorem PTree.leafWord_ne_nil (t : PTree) : t.leafWord ≠ [] := by
  intro h
  have hlen := t.leafWord_length
  have hpos := t.leaves_pos
  rw [h] at hlen
  simp at hlen
  omega

/-! ## Section 2: External Path Length (`ipl`) & Mirror Involution (`mirror`) -/

/-- External path length `IPL(τ) = ∑_{e} d_τ(e)` (total leaf depth, equivalently
    the sum of subtree leaf counts over all internal vertices). -/
def PTree.ipl : PTree → Nat
  | .leaf _ => 0
  | .node l r => l.ipl + r.ipl + l.leaves + r.leaves

/-- Total leaf depth of `t` when rooted at initial depth `d`. -/
def PTree.leafDepthSum (d : Nat) : PTree → Nat
  | .leaf _ => d
  | .node l r => l.leafDepthSum (d + 1) + r.leafDepthSum (d + 1)

theorem PTree.leafDepthSum_shift (t : PTree) (d : Nat) :
    t.leafDepthSum (d + 1) = t.leafDepthSum d + t.leaves := by
  induction t generalizing d with
  | leaf _ => simp [PTree.leafDepthSum, PTree.leaves]
  | node l r ihl ihr =>
    simp only [PTree.leafDepthSum, PTree.leaves, ihl (d + 1), ihr (d + 1)]
    omega

/-- Exact identity between recursive `ipl` and sum of root-to-leaf depths `∑ d(e)`. -/
theorem PTree.ipl_eq_leafDepthSum_zero (t : PTree) : t.ipl = t.leafDepthSum 0 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [PTree.ipl, PTree.leafDepthSum, PTree.leafDepthSum_shift, ← ihl, ← ihr]
    omega

/-- Global left-right mirror reflection of a planar binary tree. -/
def PTree.mirror : PTree → PTree
  | .leaf p => .leaf p
  | .node l r => .node r.mirror l.mirror

theorem PTree.mirror_involutive (t : PTree) : t.mirror.mirror = t := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr => simp [PTree.mirror, ihl, ihr]

theorem PTree.mirror_leaves (t : PTree) : t.mirror.leaves = t.leaves := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [PTree.mirror, PTree.leaves, ihl, ihr, Nat.add_comm]

theorem PTree.mirror_internals (t : PTree) : t.mirror.internals = t.internals := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [PTree.mirror, PTree.internals, ihl, ihr]
    omega

theorem PTree.mirror_val (t : PTree) : t.mirror.val = t.val := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [PTree.mirror, PTree.val, ihl, ihr, Nat.mul_comm]

theorem PTree.mirror_ipl (t : PTree) : t.mirror.ipl = t.ipl := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [PTree.mirror, PTree.ipl, ihl, ihr, PTree.mirror_leaves]
    omega

theorem PTree.mirror_leafWord (t : PTree) : t.mirror.leafWord = t.leafWord.reverse := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [PTree.mirror, PTree.leafWord, ihl, ihr, List.reverse_append]

/-! ## Section 3: List Sums, Products, and Range Sums -/

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Sum of a list of integers. -/
def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

/-- Sum `∑_{i=0}^{n-1} f(i)` in `Int`. -/
def intSumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSumRange f n + f n

theorem listSum_append (u v : List Nat) :
    listSum (u ++ v) = listSum u + listSum v := by
  induction u with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listProd_append (u v : List Nat) :
    listProd (u ++ v) = listProd u * listProd v := by
  induction u with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem intListSum_append (u v : List Int) :
    intListSum (u ++ v) = intListSum u + intListSum v := by
  induction u with
  | nil => simp [intListSum]
  | cons x xs ih => simp [intListSum, ih, Int.add_assoc]

theorem listSum_map_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem intListSum_map_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x = g x) :
    intListSum (xs.map f) = intListSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, intListSum]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listSum_mul_left (c : Nat) (xs : List Nat) :
    listSum (xs.map (fun x => c * x)) = c * listSum xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.mul_add]

theorem intListSum_mul_left (c : Int) (xs : List Int) :
    intListSum (xs.map (fun x => c * x)) = c * intListSum xs := by
  induction xs with
  | nil => simp [intListSum]
  | cons x xs ih => simp [intListSum, ih, Int.mul_add]

theorem intListSum_neg (xs : List Int) :
    intListSum (xs.map Neg.neg) = -intListSum xs := by
  induction xs with
  | nil => simp [intListSum]
  | cons x xs ih =>
    simp only [List.map_cons, intListSum, ih]
    omega

theorem intListSum_perm {xs ys : List Int} (h : xs.Perm ys) :
    intListSum xs = intListSum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [intListSum, ih]
  | swap x y l =>
    simp only [intListSum]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem intListSum_map_const {α : Type} (xs : List α) (c : Int) :
    intListSum (xs.map fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [intListSum]
  | cons _ xs ih =>
    simp only [List.map_cons, intListSum, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

theorem intListSum_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Int) :
    intListSum ((xs.flatMap f).map g) = intListSum (xs.map fun x => intListSum ((f x).map g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, intListSum_append, List.map_cons, intListSum, ih]

theorem length_flatMap_eq_listSum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = listSum (xs.map fun x => (f x).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, listSum, ih]

theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (hc : ∀ x ∈ xs, (f x).length = c) :
    (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hc x (by simp), ih (fun y hy => hc y (by simp [hy])), Nat.succ_mul, Nat.add_comm]

theorem intSumRange_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) :
    intSumRange f n = intSumRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem intSumRange_add (f g : Nat → Int) (n : Nat) :
    intSumRange (fun i => f i + g i) n = intSumRange f n + intSumRange g n := by
  induction n with
  | zero => simp [intSumRange]
  | succ k ih =>
    simp only [intSumRange, ih]
    omega

theorem intSumRange_sub (f g : Nat → Int) (n : Nat) :
    intSumRange (fun i => f i - g i) n = intSumRange f n - intSumRange g n := by
  induction n with
  | zero => simp [intSumRange]
  | succ k ih =>
    simp only [intSumRange, ih]
    omega

theorem intSumRange_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    intSumRange (fun i => c * f i) n = c * intSumRange f n := by
  induction n with
  | zero => simp [intSumRange]
  | succ k ih =>
    simp only [intSumRange, ih, Int.mul_add]

theorem intSumRange_shift (f : Nat → Int) (n : Nat) :
    intSumRange f (n + 1) = f 0 + intSumRange (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [intSumRange]
  | succ k ih =>
    simp only [intSumRange] at ih ⊢
    rw [ih]
    omega

theorem intSumRange_rev (f : Nat → Int) (n : Nat) :
    intSumRange (fun i => f (n - 1 - i)) n = intSumRange f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [intSumRange_shift]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0]
    have htail : intSumRange (fun i => f (k + 1 - 1 - (i + 1))) k =
                 intSumRange (fun i => f (k - 1 - i)) k := by
      apply intSumRange_congr
      intro i hi
      congr 1; omega
    rw [htail, ih, intSumRange, Int.add_comm]

theorem natCast_listSum_finRange (f : Nat → Nat) (n : Nat) :
    ((listSum ((List.finRange n).map fun i => f i.val) : Nat) : Int) =
    intSumRange (fun i => (f i : Int)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [intSumRange_shift, List.finRange_succ, List.map_cons, listSum, Int.natCast_add]
    congr 1
    rw [List.map_map]
    have hcomp : ((fun i : Fin (k + 1) => f i.val) ∘ Fin.succ) = (fun i : Fin k => f (i.val + 1)) := by
      funext i; rfl
    rw [hcomp, ih (fun i => f (i + 1))]

/-! ## Section 4: Factorials and Binomial Coefficients (`choose`) -/

/-- Natural-number factorial `n!`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_zero : factorial 0 = 1 := rfl
theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := rfl

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [factorial_succ]
    exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Binomial coefficient `choose n k = C(n, k)` via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ m => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ m =>
      rw [choose_succ_succ, ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_succ_succ, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_succ_succ, choose_zero_right, ih]
    omega

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact Nat.zero_lt_one
  | succ n ih =>
    cases k with
    | zero => rw [choose_zero_right]; exact Nat.zero_lt_one
    | succ m =>
      rw [choose_succ_succ]
      have h1 := ih (k := m) (by omega)
      omega

/-- Absorption identity: `(n + 1) * C(n, k) = (k + 1) * C(n + 1, k + 1)`. -/
theorem succ_mul_choose_eq (n k : Nat) :
    (n + 1) * choose n k = (k + 1) * choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ m => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose_zero_right, choose_one_right]
    | succ m =>
      have h1 := ih m
      have h2 := ih (m + 1)
      have hpasc1 : choose (n + 1) (m + 1) = choose n m + choose n (m + 1) := rfl
      have hpasc2 : choose (n + 2) (m + 2) = choose (n + 1) (m + 1) + choose (n + 1) (m + 2) := rfl
      rw [hpasc2]
      calc (n + 2) * choose (n + 1) (m + 1)
          = (n + 1) * choose (n + 1) (m + 1) + choose (n + 1) (m + 1) := by grind
        _ = (n + 1) * (choose n m + choose n (m + 1)) + choose (n + 1) (m + 1) := by rw [← hpasc1]
        _ = (n + 1) * choose n m + (n + 1) * choose n (m + 1) + choose (n + 1) (m + 1) := by grind
        _ = (m + 1) * choose (n + 1) (m + 1) + (m + 2) * choose (n + 1) (m + 2) + choose (n + 1) (m + 1) := by rw [h1, h2]
        _ = (m + 2) * (choose (n + 1) (m + 1) + choose (n + 1) (m + 2)) := by grind

/-- Adjacent binomial ratio identity: `C(n, k + 1) * (k + 1) = C(n, k) * (n - k)`. -/
theorem choose_succ_right_eq (n k : Nat) :
    choose n (k + 1) * (k + 1) = choose n k * (n - k) := by
  induction n generalizing k with
  | zero => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose_one_right, choose_zero_right]
    | succ m =>
      have hsub : n + 1 - (m + 1) = n - m := by omega
      rw [hsub]
      by_cases hmn : m + 1 ≤ n
      · have h1 := ih m
        have h2 := ih (m + 1)
        have hstep : 1 + (n - (m + 1)) = n - m := by omega
        calc choose (n + 1) (m + 2) * (m + 2)
            = (choose n (m + 1) + choose n (m + 2)) * (m + 2) := rfl
          _ = choose n (m + 1) * (m + 1) + choose n (m + 1) + choose n (m + 2) * (m + 2) := by grind
          _ = choose n m * (n - m) + choose n (m + 1) + choose n (m + 1) * (n - (m + 1)) := by rw [h1, h2]
          _ = choose n m * (n - m) + choose n (m + 1) * (1 + (n - (m + 1))) := by grind
          _ = choose n m * (n - m) + choose n (m + 1) * (n - m) := by rw [hstep]
          _ = (choose n m + choose n (m + 1)) * (n - m) := by grind
          _ = choose (n + 1) (m + 1) * (n - m) := rfl
      · have hlt : n + 1 < m + 2 := by omega
        have hz1 : choose (n + 1) (m + 2) = 0 := choose_eq_zero_of_lt hlt
        have hz2 : n - m = 0 := by omega
        rw [hz1, hz2]
        simp

/-- Exact factorial formula: `C(n, k) * k! * (n - k)! = n!` for all `k ≤ n`. -/
theorem choose_mul_factorial_mul_factorial {n k : Nat} (h : k ≤ n) :
    choose n k * factorial k * factorial (n - k) = factorial n := by
  induction k with
  | zero =>
    simp [choose_zero_right, factorial_zero]
  | succ m ih =>
    have hm : m ≤ n := by omega
    have hstep := choose_succ_right_eq n m
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    have hfact_sub : factorial (n - m) = (n - m) * factorial (n - (m + 1)) := by
      conv => lhs; rw [hsub, factorial_succ]
      rw [← hsub]
    calc choose n (m + 1) * factorial (m + 1) * factorial (n - (m + 1))
        = (choose n (m + 1) * (m + 1)) * factorial m * factorial (n - (m + 1)) := by
          rw [factorial_succ]; grind
      _ = (choose n m * (n - m)) * factorial m * factorial (n - (m + 1)) := by
          rw [hstep]
      _ = choose n m * factorial m * ((n - m) * factorial (n - (m + 1))) := by grind
      _ = choose n m * factorial m * factorial (n - m) := by rw [← hfact_sub]
      _ = factorial n := ih hm

/-- Binomial symmetry `C(n, n - k) = C(n, k)` for `k ≤ n`. -/
theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_factorial_mul_factorial h
  have h2 := choose_mul_factorial_mul_factorial (n := n) (k := n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at h2
  have hprod : choose n (n - k) * (factorial k * factorial (n - k)) =
               choose n k * (factorial k * factorial (n - k)) := by
    calc choose n (n - k) * (factorial k * factorial (n - k))
        = choose n (n - k) * factorial (n - k) * factorial k := by grind
      _ = factorial n := h2
      _ = choose n k * factorial k * factorial (n - k) := h1.symm
      _ = choose n k * (factorial k * factorial (n - k)) := by grind
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (factorial_pos k) (factorial_pos (n - k))) hprod

/-- Central-adjacent identity: `(n + 1) * C(2n, n + 1) = n * C(2n, n)`. -/
theorem choose_two_mul_succ (n : Nat) :
    (n + 1) * choose (2 * n) (n + 1) = n * choose (2 * n) n := by
  have h := choose_succ_right_eq (2 * n) n
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at h
  grind

theorem choose_two_mul_ge (n : Nat) : choose (2 * n) (n + 1) ≤ choose (2 * n) n := by
  have h := choose_two_mul_succ n
  by_cases hle : choose (2 * n) (n + 1) ≤ choose (2 * n) n
  · exact hle
  · have hgt : choose (2 * n) n < choose (2 * n) (n + 1) := by omega
    have h1 : (n + 1) * choose (2 * n) n < (n + 1) * choose (2 * n) (n + 1) :=
      Nat.mul_lt_mul_of_pos_left hgt (Nat.succ_pos n)
    have h2 : n * choose (2 * n) n ≤ (n + 1) * choose (2 * n) n :=
      Nat.mul_le_mul_right _ (Nat.le_succ n)
    omega

/-- Central binomial step recurrence: `(n + 1) * C(2n + 2, n + 1) = 2 * (2n + 1) * C(2n, n)`. -/
theorem choose_two_mul_step (n : Nat) :
    (n + 1) * choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * choose (2 * n) n := by
  have h1 := succ_mul_choose_eq (2 * n + 1) n
  have h2 : choose (2 * n + 1) n = choose (2 * n + 1) (n + 1) := by
    have hs := choose_symm (n := 2 * n + 1) (k := n) (by omega)
    have hsub : 2 * n + 1 - n = n + 1 := by omega
    rw [hsub] at hs
    exact hs.symm
  have h3 : choose (2 * (n + 1)) (n + 1) = 2 * choose (2 * n + 1) n := by
    have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [heq, choose_succ_succ, ← h2]
    omega
  have h4 := choose_succ_right_eq (2 * n + 1) n
  have hsub4 : 2 * n + 1 - n = n + 1 := by omega
  rw [hsub4] at h4
  have h5 := succ_mul_choose_eq (2 * n) n
  rw [h3]
  -- (n + 1) * (2 * C(2n + 1, n)) = 2 * ((n + 1) * C(2n + 1, n + 1)) = 2 * (2n + 1) * C(2n, n)
  rw [h2] at ⊢
  calc (n + 1) * (2 * choose (2 * n + 1) (n + 1))
      = 2 * ((n + 1) * choose (2 * n + 1) (n + 1)) := by grind
    _ = 2 * ((2 * n + 1) * choose (2 * n) n) := by rw [← h5]
    _ = 2 * (2 * n + 1) * choose (2 * n) n := by grind

/-- Helper: range sum over `List.finRange (n + 1)` splits off the last term. -/
theorem listSum_finRange_succ_last (f : Nat → Nat) (n : Nat) :
    listSum ((List.finRange (n + 1)).map fun i => f i.val) =
    listSum ((List.finRange n).map fun i => f i.val) + f n := by
  have h : ((listSum ((List.finRange (n + 1)).map fun i => f i.val) : Nat) : Int) =
           ((listSum ((List.finRange n).map fun i => f i.val) + f n : Nat) : Int) := by
    rw [Int.natCast_add, natCast_listSum_finRange, natCast_listSum_finRange, intSumRange]
  exact Int.ofNat.inj h

/-- Helper: range sum over `List.finRange (n + 1)` splits off the first term. -/
theorem listSum_finRange_succ_first (f : Nat → Nat) (n : Nat) :
    listSum ((List.finRange (n + 1)).map fun i => f i.val) =
    f 0 + listSum ((List.finRange n).map fun i => f (i.val + 1)) := by
  rw [List.finRange_succ, List.map_cons, listSum, List.map_map]
  congr 1

/-- Binomial sum identity: `∑_{k=0}^{n} C(n, k) = 2^n`. -/
theorem sum_choose_eq_pow (n : Nat) :
    listSum ((List.finRange (n + 1)).map fun k => choose n k.val) = 2 ^ n := by
  induction n with
  | zero => simp [List.finRange, listSum, choose]
  | succ m ih =>
    rw [listSum_finRange_succ_first (fun k => choose (m + 1) k) (m + 1)]
    simp only [choose_zero_right]
    have hsplit :
        listSum ((List.finRange (m + 1)).map fun k => choose (m + 1) (k.val + 1)) =
        listSum ((List.finRange (m + 1)).map fun k => choose m k.val) +
        listSum ((List.finRange (m + 1)).map fun k => choose m (k.val + 1)) := by
      have h : ((listSum ((List.finRange (m + 1)).map fun k => choose (m + 1) (k.val + 1)) : Nat) : Int) =
               ((listSum ((List.finRange (m + 1)).map fun k => choose m k.val) +
                 listSum ((List.finRange (m + 1)).map fun k => choose m (k.val + 1)) : Nat) : Int) := by
        rw [Int.natCast_add,
            natCast_listSum_finRange (fun k => choose (m + 1) (k + 1)) (m + 1),
            natCast_listSum_finRange (fun k => choose m k) (m + 1),
            natCast_listSum_finRange (fun k => choose m (k + 1)) (m + 1),
            ← intSumRange_add]
        apply intSumRange_congr
        intro i _
        rw [choose_succ_succ, Int.natCast_add]
      exact Int.ofNat.inj h
    rw [hsplit, ih]
    have htail : 1 + listSum ((List.finRange (m + 1)).map fun k => choose m (k.val + 1)) = 2 ^ m := by
      have hlast := listSum_finRange_succ_last (fun k => choose m (k + 1)) m
      rw [choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.add_zero] at hlast
      rw [hlast]
      have hfirst := listSum_finRange_succ_first (fun k => choose m k) m
      rw [choose_zero_right] at hfirst
      rw [Nat.add_zero, ← hfirst, ih]
    rw [Nat.pow_succ]
    omega

/-- **Chu–Vandermonde Identity:**
    `∑_{b=0}^{j} C(a₁, b) * C(a₂, j - b) = C(a₁ + a₂, j)`. -/
theorem vandermonde_choose (a₁ a₂ j : Nat) :
    listSum ((List.finRange (j + 1)).map fun b => choose a₁ b.val * choose a₂ (j - b.val)) =
    choose (a₁ + a₂) j := by
  induction a₁ generalizing j with
  | zero =>
    rw [listSum_finRange_succ_first (fun b => choose 0 b * choose a₂ (j - b)) j]
    simp only [choose_zero_right, Nat.one_mul, Nat.sub_zero, Nat.zero_add]
    have hzero : listSum ((List.finRange j).map fun b => choose 0 (b.val + 1) * choose a₂ (j - (b.val + 1))) = 0 := by
      have hc : listSum ((List.finRange j).map fun b => choose 0 (b.val + 1) * choose a₂ (j - (b.val + 1))) =
                listSum ((List.finRange j).map fun _ => 0) := by
        apply listSum_map_congr; intro b _; simp [choose_zero_succ]
      rw [hc]
      have hz : ∀ xs : List (Fin j), listSum (xs.map fun _ => 0) = 0 := by
        intro xs; induction xs with
        | nil => rfl
        | cons _ tl iht => simp [listSum, iht]
      exact hz _
    rw [hzero, Nat.add_zero]
  | succ m ih =>
    cases j with
    | zero =>
      simp [List.finRange, listSum, choose_zero_right]
    | succ r =>
      have hadd : m + 1 + a₂ = (m + a₂) + 1 := by omega
      rw [hadd, choose_succ_succ, ← ih r, ← ih (r + 1)]
      rw [listSum_finRange_succ_first (fun b => choose (m + 1) b * choose a₂ (r + 1 - b)) (r + 1)]
      simp only [choose_zero_right, Nat.one_mul, Nat.sub_zero]
      have hsplit :
          listSum ((List.finRange (r + 1)).map fun b =>
            choose (m + 1) (b.val + 1) * choose a₂ (r + 1 - (b.val + 1))) =
          listSum ((List.finRange (r + 1)).map fun b =>
            choose m b.val * choose a₂ (r - b.val)) +
          listSum ((List.finRange (r + 1)).map fun b =>
            choose m (b.val + 1) * choose a₂ (r - b.val)) := by
        have h :
            ((listSum ((List.finRange (r + 1)).map fun b =>
              choose (m + 1) (b.val + 1) * choose a₂ (r + 1 - (b.val + 1))) : Nat) : Int) =
            ((listSum ((List.finRange (r + 1)).map fun b =>
              choose m b.val * choose a₂ (r - b.val)) +
              listSum ((List.finRange (r + 1)).map fun b =>
              choose m (b.val + 1) * choose a₂ (r - b.val)) : Nat) : Int) := by
          rw [Int.natCast_add,
              natCast_listSum_finRange (fun b => choose (m + 1) (b + 1) * choose a₂ (r + 1 - (b + 1))) (r + 1),
              natCast_listSum_finRange (fun b => choose m b * choose a₂ (r - b)) (r + 1),
              natCast_listSum_finRange (fun b => choose m (b + 1) * choose a₂ (r - b)) (r + 1),
              ← intSumRange_add]
          apply intSumRange_congr
          intro i _
          have hsub : r + 1 - (i + 1) = r - i := by omega
          rw [hsub, choose_succ_succ, Nat.add_mul, Int.natCast_add]
        exact Int.ofNat.inj h
      rw [hsplit]
      have hsecond := listSum_finRange_succ_first (fun b => choose m b * choose a₂ (r + 1 - b)) (r + 1)
      simp only [choose_zero_right, Nat.one_mul, Nat.sub_zero] at hsecond
      have hcongr :
          listSum ((List.finRange (r + 1)).map fun b =>
            choose m (b.val + 1) * choose a₂ (r + 1 - (b.val + 1))) =
          listSum ((List.finRange (r + 1)).map fun b =>
            choose m (b.val + 1) * choose a₂ (r - b.val)) := by
        apply listSum_map_congr
        intro b _; congr 2; omega
      rw [hcongr] at hsecond
      omega

/-! ## Section 5: Catalan Numbers & Exact Binomial Equivalence -/

/-- Catalan numbers defined via the Segner / Dyson–Schwinger convolution recurrence. -/
def catalan : Nat → Nat
  | 0 => 1
  | n + 1 =>
    listSum ((List.finRange (n + 1)).map fun i =>
      catalan i.val * catalan (n - i.val))
termination_by n => n
decreasing_by all_goals omega

theorem catalan_zero : catalan 0 = 1 := by simp [catalan]
theorem catalan_succ (n : Nat) :
    catalan (n + 1) = listSum ((List.finRange (n + 1)).map fun i =>
      catalan i.val * catalan (n - i.val)) := by
  rw [catalan]

theorem catalan_one : catalan 1 = 1 := by
  simp [catalan_succ, catalan_zero, listSum, List.finRange]
theorem catalan_two : catalan 2 = 2 := by
  simp [catalan_succ, catalan_zero, listSum, List.finRange]
theorem catalan_three : catalan 3 = 5 := by
  simp [catalan_succ, catalan_zero, listSum, List.finRange]
theorem catalan_four : catalan 4 = 14 := by
  rw [catalan_succ]
  change catalan 0 * catalan 3 + (catalan 1 * catalan 2 + (catalan 2 * catalan 1 + (catalan 3 * catalan 0 + 0))) = 14
  rw [catalan_zero, catalan_one, catalan_two, catalan_three]
theorem catalan_five : catalan 5 = 42 := by
  rw [catalan_succ]
  change catalan 0 * catalan 4 + (catalan 1 * catalan 3 + (catalan 2 * catalan 2 + (catalan 3 * catalan 1 + (catalan 4 * catalan 0 + 0)))) = 42
  rw [catalan_zero, catalan_one, catalan_two, catalan_three, catalan_four]

/-- Closed-form binomial Catalan sequence `C_n = C(2n, n) - C(2n, n + 1)`. -/
private def catBin (n : Nat) : Nat := choose (2 * n) n - choose (2 * n) (n + 1)

private theorem catBin_mul_succ (n : Nat) : (n + 1) * catBin n = choose (2 * n) n := by
  unfold catBin
  have hle := choose_two_mul_ge n
  have hsucc := choose_two_mul_succ n
  rw [Nat.mul_sub_left_distrib, hsucc]
  grind

private theorem catBin_ratio (n : Nat) :
    (n + 2) * catBin (n + 1) = 2 * (2 * n + 1) * catBin n := by
  have h1 : (n + 1) * ((n + 2) * catBin (n + 1)) = 2 * (2 * n + 1) * choose (2 * n) n := by
    rw [catBin_mul_succ (n + 1)]
    exact choose_two_mul_step n
  have h2 : (n + 1) * (2 * (2 * n + 1) * catBin n) = 2 * (2 * n + 1) * choose (2 * n) n := by
    calc (n + 1) * (2 * (2 * n + 1) * catBin n)
        = 2 * (2 * n + 1) * ((n + 1) * catBin n) := by grind
      _ = 2 * (2 * n + 1) * choose (2 * n) n := by rw [catBin_mul_succ]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (h1.trans h2.symm)

/-- Signed generating coefficients `B_0 = 1`, `B_{n+1} = -2 * catBin n` of `√(1 - 4x)`. -/
private def catDisc : Nat → Int
  | 0 => 1
  | n + 1 => -2 * (catBin n : Int)

private theorem catDisc_rec (n : Nat) :
    ((n + 1 : Nat) : Int) * catDisc (n + 1) = (4 * (n : Int) - 2) * catDisc n := by
  cases n with
  | zero =>
    simp [catDisc, catBin, choose]
  | succ k =>
    simp only [catDisc]
    have hrat := catBin_ratio k
    have hratZ : (((k + 2) * catBin (k + 1) : Nat) : Int) =
                 ((2 * (2 * k + 1) * catBin k : Nat) : Int) := congrArg Nat.cast hrat
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hratZ ⊢
    grind

private def catDiscSq (n : Nat) : Int :=
  intSumRange (fun i => catDisc i * catDisc (n - i)) (n + 1)

private theorem catDiscSq_deriv_rec (n : Nat) :
    ((n + 1 : Nat) : Int) * catDiscSq (n + 1) =
    4 * ((n : Int) - 1) * catDiscSq n := by
  -- Step 1: Leibniz rule for Cauchy square:
  --   (n + 1) * ∑_{i=0}^{n+1} B_i B_{n+1-i} = 2 * ∑_{j=0}^{n} (j + 1) B_{j+1} B_{n-j}
  have hleib :
      ((n + 1 : Nat) : Int) * catDiscSq (n + 1) =
      2 * intSumRange (fun j => ((j + 1 : Nat) : Int) * catDisc (j + 1) * catDisc (n - j)) (n + 1) := by
    have hsym :
        intSumRange (fun i => (i : Int) * (catDisc i * catDisc (n + 1 - i))) (n + 2) =
        intSumRange (fun i => ((n + 1 - i : Nat) : Int) * (catDisc i * catDisc (n + 1 - i))) (n + 2) := by
      rw [← intSumRange_rev (fun i => (i : Int) * (catDisc i * catDisc (n + 1 - i))) (n + 2)]
      apply intSumRange_congr
      intro i hi
      have h1 : n + 2 - 1 - i = n + 1 - i := by omega
      have h2 : n + 1 - (n + 1 - i) = i := by omega
      rw [h1, h2, Int.mul_comm (catDisc (n + 1 - i)) (catDisc i)]
    have hsum :
        ((n + 1 : Nat) : Int) * catDiscSq (n + 1) =
        2 * intSumRange (fun i => (i : Int) * (catDisc i * catDisc (n + 1 - i))) (n + 2) := by
      unfold catDiscSq
      rw [← intSumRange_mul_left]
      have hsplit :
          intSumRange (fun i => ((n + 1 : Nat) : Int) * (catDisc i * catDisc (n + 1 - i))) (n + 2) =
          intSumRange (fun i => (i : Int) * (catDisc i * catDisc (n + 1 - i))) (n + 2) +
          intSumRange (fun i => ((n + 1 - i : Nat) : Int) * (catDisc i * catDisc (n + 1 - i))) (n + 2) := by
        rw [← intSumRange_add]
        apply intSumRange_congr
        intro i hi
        have hnat : i + (n + 1 - i) = n + 1 := by omega
        have hint : (i : Int) + ((n + 1 - i : Nat) : Int) = ((n + 1 : Nat) : Int) := by
          rw [← Int.natCast_add, hnat]
        grind
      rw [hsplit, ← hsym]
      omega
    rw [hsum]
    congr 1
    rw [intSumRange_shift]
    simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add]
    apply intSumRange_congr
    intro j _
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub, Int.mul_assoc]
  -- Step 2: Substitute (j + 1) * B_{j+1} = (4j - 2) * B_j
  have hsub :
      intSumRange (fun j => ((j + 1 : Nat) : Int) * catDisc (j + 1) * catDisc (n - j)) (n + 1) =
      4 * intSumRange (fun j => (j : Int) * (catDisc j * catDisc (n - j))) (n + 1) -
      2 * catDiscSq n := by
    unfold catDiscSq
    rw [← intSumRange_mul_left 4, ← intSumRange_mul_left 2, ← intSumRange_sub]
    apply intSumRange_congr
    intro j _
    rw [catDisc_rec j]
    grind
  -- Step 3: Symmetry 2 * ∑_{j=0}^n j B_j B_{n-j} = n * ∑_{j=0}^n B_j B_{n-j}
  have hsym2 :
      2 * intSumRange (fun j => (j : Int) * (catDisc j * catDisc (n - j))) (n + 1) =
      (n : Int) * catDiscSq n := by
    have hrev :
        intSumRange (fun j => (j : Int) * (catDisc j * catDisc (n - j))) (n + 1) =
        intSumRange (fun j => ((n - j : Nat) : Int) * (catDisc j * catDisc (n - j))) (n + 1) := by
      rw [← intSumRange_rev (fun j => (j : Int) * (catDisc j * catDisc (n - j))) (n + 1)]
      apply intSumRange_congr
      intro j hj
      have h1 : n + 1 - 1 - j = n - j := by omega
      have h2 : n - (n - j) = j := by omega
      rw [h1, h2, Int.mul_comm (catDisc (n - j)) (catDisc j)]
    unfold catDiscSq
    rw [← intSumRange_mul_left (n : Int)]
    have hadd :
        intSumRange (fun j => (n : Int) * (catDisc j * catDisc (n - j))) (n + 1) =
        intSumRange (fun j => (j : Int) * (catDisc j * catDisc (n - j))) (n + 1) +
        intSumRange (fun j => ((n - j : Nat) : Int) * (catDisc j * catDisc (n - j))) (n + 1) := by
      rw [← intSumRange_add]
      apply intSumRange_congr
      intro j hj
      have hnat : j + (n - j) = n := by omega
      have hint : (j : Int) + ((n - j : Nat) : Int) = (n : Int) := by
        rw [← Int.natCast_add, hnat]
      grind
    rw [hadd, ← hrev]
    omega
  rw [hleib, hsub]
  grind

private theorem catDiscSq_zero_of_ge_two (k : Nat) : catDiscSq (k + 2) = 0 := by
  induction k with
  | zero =>
    have h := catDiscSq_deriv_rec 1
    have h1 : (2 : Int) * catDiscSq 2 = 0 := by
      simpa using h
    have h2 : catDiscSq 2 = 0 := by omega
    exact h2
  | succ m ih =>
    have h := catDiscSq_deriv_rec (m + 2)
    rw [ih, Int.mul_zero] at h
    have hpos : (((m + 3 : Nat) : Int)) ≠ 0 := by omega
    exact (Int.mul_eq_zero.mp h).resolve_left hpos

private theorem catBin_segner (k : Nat) :
    catBin (k + 1) = listSum ((List.finRange (k + 1)).map fun i =>
      catBin i.val * catBin (k - i.val)) := by
  have hz := catDiscSq_zero_of_ge_two k
  unfold catDiscSq at hz
  -- Peel off i = 0 and i = k + 2 from ∑_{i=0}^{k+2} B_i B_{k+2-i} = 0
  rw [intSumRange, intSumRange_shift] at hz
  have hsub0 : k + 2 - 0 = k + 2 := by omega
  have hsublast : k + 2 - (k + 2) = 0 := by omega
  rw [hsub0, hsublast] at hz
  have hmid :
      intSumRange (fun i => catDisc (i + 1) * catDisc (k + 2 - (i + 1))) (k + 1) =
      4 * intSumRange (fun i => ((catBin i * catBin (k - i) : Nat) : Int)) (k + 1) := by
    rw [← intSumRange_mul_left]
    apply intSumRange_congr
    intro i hi
    have hsub : k + 2 - (i + 1) = (k - i) + 1 := by omega
    rw [hsub]
    simp only [catDisc, Int.natCast_mul]
    grind
  rw [hmid] at hz
  simp only [catDisc] at hz
  rw [← natCast_listSum_finRange (fun i => catBin i * catBin (k - i)) (k + 1)] at hz
  have heq : (catBin (k + 1) : Int) =
             ((listSum ((List.finRange (k + 1)).map fun i => catBin i.val * catBin (k - i.val)) : Nat) : Int) := by
    omega
  exact Int.ofNat.inj heq

/-- **Exact Catalan Closed Form:**
    The Segner-recurrence Catalan number equals `C(2n, n) - C(2n, n + 1)` for all `n`. -/
theorem catalan_eq_choose_sub (n : Nat) :
    catalan n = choose (2 * n) n - choose (2 * n) (n + 1) := by
  change catalan n = catBin n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [catalan_zero, catBin, choose]
    | succ k =>
      rw [catalan_succ, catBin_segner]
      apply listSum_map_congr
      intro i _
      have hi1 : i.val < k + 1 := i.isLt
      have hi2 : k - i.val < k + 1 := by omega
      rw [ih i.val hi1, ih (k - i.val) hi2]

/-- **Exact Catalan Binomial Identity:** `(n + 1) * C_n = C(2n, n)`. -/
theorem catalan_mul_succ (n : Nat) : (n + 1) * catalan n = choose (2 * n) n := by
  rw [catalan_eq_choose_sub]
  exact catBin_mul_succ n

/-- **Exact Catalan Quotient Formula:** `C_n = C(2n, n) / (n + 1)`. -/
theorem catalan_eq_choose_div (n : Nat) : catalan n = choose (2 * n) n / (n + 1) := by
  rw [← catalan_mul_succ, Nat.mul_div_right _ (Nat.succ_pos n)]

/-- **Exact Catalan Ratio Recurrence:** `(n + 2) * C_{n+1} = 2 * (2n + 1) * C_n`. -/
theorem catalan_ratio_recurrence (n : Nat) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  rw [catalan_eq_choose_sub (n + 1), catalan_eq_choose_sub n]
  exact catBin_ratio n

/-- Every Catalan number is strictly positive (`C_n > 0`). -/
theorem catalan_pos (n : Nat) : 0 < catalan n := by
  have h1 := catalan_mul_succ n
  have h2 : 0 < choose (2 * n) n := choose_pos (by omega)
  match Nat.eq_zero_or_pos (catalan n) with
  | Or.inl hz =>
    rw [hz, Nat.mul_zero] at h1
    omega
  | Or.inr hpos => exact hpos

end PrimeLeaf2
