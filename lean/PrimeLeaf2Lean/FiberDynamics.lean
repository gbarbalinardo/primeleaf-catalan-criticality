import PrimeLeaf2Lean.Basic
import PrimeLeaf2Lean.Entanglement

namespace PrimeLeaf2

/-!
# FiberDynamics: External Path Length Invariance, Pachner Rotation Deltas,
Mirror-Odd Orthogonality, and Exact Bush-Quotient NNI Orbit Identity

Finite combinatorial and orbit-averaging ingredients supporting Section 3
(`thm:bush_nni`, `thm:ipl_bound`) of Paper 2
(*Catalan Criticality in the Prime-Leaf Tree Gas*).
Generating-function recurrences, spectral inequalities, and asymptotic limits
are proved on paper.
-/

/-! ## Section 1: Internal Node-Swaps (`σ_v`), Chirality Laplacian `L_σ`, and `IPL ∈ ker(L_σ)` -/

/-- A single internal node-swap `(l, r) ↔ (r, l)` at an internal vertex. -/
inductive SwapStep : PTree → PTree → Prop where
  | root (l r : PTree) : SwapStep (.node l r) (.node r l)
  | left {l l' : PTree} (r : PTree) : SwapStep l l' → SwapStep (.node l r) (.node l' r)
  | right (l : PTree) {r r' : PTree} : SwapStep r r' → SwapStep (.node l r) (.node l r')

theorem SwapStep.symm {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) : SwapStep t₂ t₁ := by
  induction h with
  | root l r => exact .root r l
  | left r _ ih => exact .left r ih
  | right l _ ih => exact .right l ih

theorem swapStep_preserves_leaves {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    t₁.leaves = t₂.leaves := by
  induction h with
  | root l r => simp [PTree.leaves, Nat.add_comm]
  | left r _ ih => simp [PTree.leaves, ih]
  | right l _ ih => simp [PTree.leaves, ih]

theorem swapStep_preserves_internals {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    t₁.internals = t₂.internals := by
  have h1 := t₁.internals_add_one
  have h2 := t₂.internals_add_one
  have hl := swapStep_preserves_leaves h
  omega

/-- Reflexive-transitive closure of node-swaps (unordered bush equivalence). -/
inductive SwapEquiv : PTree → PTree → Prop where
  | refl (t : PTree) : SwapEquiv t t
  | step {t₁ t₂ t₃ : PTree} : SwapStep t₁ t₂ → SwapEquiv t₂ t₃ → SwapEquiv t₁ t₃

theorem SwapEquiv.single {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) : SwapEquiv t₁ t₂ :=
  .step h (.refl t₂)

theorem SwapEquiv.trans {t₁ t₂ t₃ : PTree} (h₁ : SwapEquiv t₁ t₂) (h₂ : SwapEquiv t₂ t₃) :
    SwapEquiv t₁ t₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

theorem SwapEquiv.symm {t₁ t₂ : PTree} (h : SwapEquiv t₁ t₂) : SwapEquiv t₂ t₁ := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact ih.trans (.single hs.symm)

theorem SwapEquiv.left {l l' : PTree} (r : PTree) (h : SwapEquiv l l') :
    SwapEquiv (.node l r) (.node l' r) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.left r hs) ih

theorem SwapEquiv.right (l : PTree) {r r' : PTree} (h : SwapEquiv r r') :
    SwapEquiv (.node l r) (.node l r') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.right l hs) ih

theorem swapEquiv_preserves_internals {t₁ t₂ : PTree} (h : SwapEquiv t₁ t₂) :
    t₁.internals = t₂.internals := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (swapStep_preserves_internals hs).trans ih

/-- Explicit chirality swap operator `σ_v` acting at the internal node addressed by
    root-to-node path `v : List Bool` (`false` = left, `true` = right). -/
def PTree.swapAt : List Bool → PTree → PTree
  | _, .leaf p => .leaf p
  | [], .node l r => .node r l
  | false :: ps, .node l r => .node (l.swapAt ps) r
  | true :: ps, .node l r => .node l (r.swapAt ps)

/-- Enumeration of all internal vertex addresses of a tree `t`. -/
def PTree.intPaths : PTree → List (List Bool)
  | .leaf _ => []
  | .node l r =>
    [] :: (l.intPaths.map (false :: ·)) ++ (r.intPaths.map (true :: ·))

theorem PTree.intPaths_length (t : PTree) : t.intPaths.length = t.internals := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [PTree.intPaths, PTree.internals, ihl, ihr]
    omega

theorem PTree.swapAt_involutive (path : List Bool) (t : PTree) :
    (t.swapAt path).swapAt path = t := by
  induction path generalizing t with
  | nil =>
    cases t <;> rfl
  | cons b ps ih =>
    cases t with
    | leaf _ => rfl
    | node l r =>
      cases b <;> simp [PTree.swapAt, ih]

theorem PTree.swapAt_leaves (path : List Bool) (t : PTree) :
    (t.swapAt path).leaves = t.leaves := by
  induction path generalizing t with
  | nil =>
    cases t with
    | leaf _ => rfl
    | node l r => simp [PTree.swapAt, PTree.leaves, Nat.add_comm]
  | cons b ps ih =>
    cases t with
    | leaf _ => rfl
    | node l r =>
      cases b <;> simp [PTree.swapAt, PTree.leaves, ih]

theorem PTree.swapAt_swapEquiv (path : List Bool) (t : PTree) :
    SwapEquiv t (t.swapAt path) := by
  induction path generalizing t with
  | nil =>
    cases t with
    | leaf _ => exact .refl _
    | node l r => exact .single (.root l r)
  | cons b ps ih =>
    cases t with
    | leaf _ => exact .refl _
    | node l r =>
      cases b with
      | false => exact (ih l).left r
      | true => exact (ih r).right l

/-- **Microscopic Swap Invariance (`ipl_swapStep_invariant`):**
    External path length `ipl` is strictly invariant under every elementary swap step. -/
theorem ipl_swapStep_invariant {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    t₁.ipl = t₂.ipl := by
  induction h with
  | root l r =>
    simp only [PTree.ipl]
    omega
  | left r hs ih =>
    have hl := swapStep_preserves_leaves hs
    simp only [PTree.ipl, ih, hl]
  | right l hs ih =>
    have hr := swapStep_preserves_leaves hs
    simp only [PTree.ipl, ih, hr]

theorem ipl_swapEquiv_invariant {t₁ t₂ : PTree} (h : SwapEquiv t₁ t₂) :
    t₁.ipl = t₂.ipl := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (ipl_swapStep_invariant hs).trans ih

/-- **Pathwise Swap Invariance (`ipl_swap_invariant`):**
    Structural induction proving `ipl` is strictly invariant under EVERY child swap `σ_v`. -/
theorem ipl_swap_invariant (path : List Bool) (t : PTree) :
    (t.swapAt path).ipl = t.ipl := by
  induction path generalizing t with
  | nil =>
    cases t with
    | leaf _ => rfl
    | node l r =>
      simp only [PTree.swapAt, PTree.ipl]
      omega
  | cons b ps ih =>
    cases t with
    | leaf _ => rfl
    | node l r =>
      cases b with
      | false =>
        simp only [PTree.swapAt, PTree.ipl, ih l, PTree.swapAt_leaves]
      | true =>
        simp only [PTree.swapAt, PTree.ipl, ih r, PTree.swapAt_leaves]

/-- Chirality Laplacian `L_σ(f)(τ) = ∑_{v ∈ int(τ)} (f(τ) - f(σ_v τ))`. -/
def chiralityLaplacian (f : PTree → Int) (t : PTree) : Int :=
  intListSum (t.intPaths.map fun v => f t - f (t.swapAt v))

/-- **Corollary (`ipl_in_ker_chiralityLaplacian`):**
    `IPL ∈ ker(L_σ)` — the chirality Laplacian annihilates `ipl` identically on every tree! -/
theorem ipl_in_ker_chiralityLaplacian (t : PTree) :
    chiralityLaplacian (fun u => (u.ipl : Int)) t = 0 := by
  unfold chiralityLaplacian
  have hcongr :
      intListSum (t.intPaths.map fun v => (t.ipl : Int) - ((t.swapAt v).ipl : Int)) =
      intListSum (t.intPaths.map fun _ => (0 : Int)) := by
    apply intListSum_map_congr
    intro v _
    rw [ipl_swap_invariant v t, Int.sub_self]
  rw [hcongr, intListSum_map_const, Int.mul_zero]

/-! ## Section 2: Pachner Rotations & Exact `ipl` Rotation Delta -/

/-- A single 2-2 Pachner rotation `((a, b), c) ↔ (a, (b, c))` at an internal edge. -/
inductive RotStep : PTree → PTree → Prop where
  | rotR (a b c : PTree) : RotStep (.node (.node a b) c) (.node a (.node b c))
  | rotL (a b c : PTree) : RotStep (.node a (.node b c)) (.node (.node a b) c)
  | left {l l' : PTree} (r : PTree) : RotStep l l' → RotStep (.node l r) (.node l' r)
  | right (l : PTree) {r r' : PTree} : RotStep r r' → RotStep (.node l r) (.node l r')

/-- Contextualized right-rotation step tracking the exact rotated subtrees `(a, b, c)`
    occurring at arbitrary depth inside a tree. -/
inductive RotStepWith (a b c : PTree) : PTree → PTree → Prop where
  | here : RotStepWith a b c (.node (.node a b) c) (.node a (.node b c))
  | left {l l' : PTree} (r : PTree) : RotStepWith a b c l l' → RotStepWith a b c (.node l r) (.node l' r)
  | right (l : PTree) {r r' : PTree} : RotStepWith a b c r r' → RotStepWith a b c (.node l r) (.node l r')

theorem rotStepWith_preserves_leaves {a b c t₁ t₂ : PTree} (h : RotStepWith a b c t₁ t₂) :
    t₁.leaves = t₂.leaves := by
  induction h with
  | here => simp only [PTree.leaves]; omega
  | left r _ ih => simp only [PTree.leaves, ih]
  | right l _ ih => simp only [PTree.leaves, ih]

/-- **Root Pachner Rotation Delta (`ipl_rot_delta`):**
    A Pachner right-rotation `⟨⟨a, b⟩, c⟩ → ⟨a, ⟨b, c⟩⟩` shifts `ipl` by exactly
    `c.leaves - a.leaves` (signed `Int`). -/
theorem ipl_rot_delta (a b c : PTree) :
    ((PTree.node a (.node b c)).ipl : Int) - ((PTree.node (.node a b) c).ipl : Int) =
    (c.leaves : Int) - (a.leaves : Int) := by
  simp only [PTree.ipl, PTree.leaves, Int.natCast_add]
  omega

/-- Reverse Pachner left-rotation `⟨a, ⟨b, c⟩⟩ → ⟨⟨a, b⟩, c⟩` shifts `ipl` by `a.leaves - c.leaves`. -/
theorem ipl_rot_delta_symm (a b c : PTree) :
    ((PTree.node (.node a b) c).ipl : Int) - ((PTree.node a (.node b c)).ipl : Int) =
    (a.leaves : Int) - (c.leaves : Int) := by
  simp only [PTree.ipl, PTree.leaves, Int.natCast_add]
  omega

/-- **Context-Independent Pachner Rotation Delta (`ipl_rotStepWith_delta`):**
    Context-independence: a Pachner rotation of `(a, b, c)` at ANY depth inside a larger
    tree shifts the global `ipl` by the exact same `c.leaves - a.leaves`! -/
theorem ipl_rotStepWith_delta {a b c t₁ t₂ : PTree} (h : RotStepWith a b c t₁ t₂) :
    (t₂.ipl : Int) - (t₁.ipl : Int) = (c.leaves : Int) - (a.leaves : Int) := by
  induction h with
  | here => exact ipl_rot_delta a b c
  | left r hstep ih =>
    have hl := rotStepWith_preserves_leaves hstep
    simp only [PTree.ipl, Int.natCast_add, hl]
    omega
  | right l hstep ih =>
    have hr := rotStepWith_preserves_leaves hstep
    simp only [PTree.ipl, Int.natCast_add, hr]
    omega

/-! ## Section 3: Canonical Bushes, Planar Embedding Orbits, and Mirror-Odd Orthogonality -/

/-- Total lexicographic comparison on `PTree`. -/
def PTree.cmp : PTree → PTree → Ordering
  | .leaf p, .leaf q => compare p q
  | .leaf _, .node _ _ => .lt
  | .node _ _, .leaf _ => .gt
  | .node l₁ r₁, .node l₂ r₂ =>
    match l₁.cmp l₂ with
    | .eq => r₁.cmp r₂
    | o => o

theorem PTree.cmp_refl (t : PTree) : t.cmp t = .eq := by
  induction t with
  | leaf p => simp [PTree.cmp, compare, compareOfLessAndEq]
  | node l r ihl ihr => simp [PTree.cmp, ihl, ihr]

theorem PTree.cmp_eq_iff (t₁ t₂ : PTree) : t₁.cmp t₂ = .eq ↔ t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | leaf p =>
    cases t₂ with
    | leaf q =>
      simp only [PTree.cmp, compare, compareOfLessAndEq]
      split
      · constructor
        · intro h; cases h
        · intro h; injection h with h; omega
      · split
        · constructor
          · intro _; congr 1
          · intro _; rfl
        · constructor
          · intro h; cases h
          · intro h; injection h with h; contradiction
    | node _ _ => simp [PTree.cmp]
  | node l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => simp [PTree.cmp]
    | node l₂ r₂ =>
      simp only [PTree.cmp]
      cases h : l₁.cmp l₂
      · simp
        intro hl; subst hl; rw [PTree.cmp_refl] at h; cases h
      · rw [ihr r₂]
        have hl : l₁ = l₂ := (ihl l₂).mp h
        subst hl
        simp
      · simp
        intro hl; subst hl; rw [PTree.cmp_refl] at h; cases h

theorem PTree.cmp_swap (t₁ t₂ : PTree) : t₁.cmp t₂ = (t₂.cmp t₁).swap := by
  induction t₁ generalizing t₂ with
  | leaf p =>
    cases t₂ with
    | leaf q =>
      simp only [PTree.cmp, compare, compareOfLessAndEq]
      by_cases hlt : p < q
      · have h1 : ¬(q < p) := by omega
        have h2 : ¬(q = p) := by omega
        simp [hlt, h1, h2]
      · by_cases heq : p = q
        · subst heq; simp
        · have hgt : q < p := by omega
          simp [hlt, heq, hgt]
    | node _ _ => rfl
  | node l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ => rfl
    | node l₂ r₂ =>
      simp only [PTree.cmp]
      rw [ihl l₂, ihr r₂]
      cases l₂.cmp l₁ <;> rfl

/-- Canonical representative of an unordered bush `b ∈ B_n`. -/
def canonBush : PTree → PTree
  | .leaf p => .leaf p
  | .node l r =>
    let cl := canonBush l
    let cr := canonBush r
    if cl.cmp cr == .gt then .node cr cl else .node cl cr

theorem canonBush_node_comm (l r : PTree) :
    canonBush (.node l r) = canonBush (.node r l) := by
  simp only [canonBush]
  have hswap := PTree.cmp_swap (canonBush l) (canonBush r)
  cases h : (canonBush r).cmp (canonBush l)
  · rw [h] at hswap; simp [hswap]
  · have heq : canonBush r = canonBush l := (PTree.cmp_eq_iff _ _).mp h
    simp [heq]
  · rw [h] at hswap; simp [hswap]

theorem canonBush_node_congr {l₁ l₂ r₁ r₂ : PTree}
    (hl : canonBush l₁ = canonBush l₂) (hr : canonBush r₁ = canonBush r₂) :
    canonBush (.node l₁ r₁) = canonBush (.node l₂ r₂) := by
  simp only [canonBush, hl, hr]

theorem swapStep_preserves_canonBush {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    canonBush t₁ = canonBush t₂ := by
  induction h with
  | root l r => exact canonBush_node_comm l r
  | left r _ ih => simp [canonBush, ih]
  | right l _ ih => simp [canonBush, ih]

theorem swapEquiv_preserves_canonBush {t₁ t₂ : PTree} (h : SwapEquiv t₁ t₂) :
    canonBush t₁ = canonBush t₂ := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact (swapStep_preserves_canonBush hs).trans ih

theorem swapEquiv_canonBush (t : PTree) : SwapEquiv t (canonBush t) := by
  induction t with
  | leaf _ => exact .refl _
  | node l r ihl ihr =>
    simp only [canonBush]
    have hstep : SwapEquiv (.node l r) (.node (canonBush l) (canonBush r)) :=
      (ihl.left r).trans (ihr.right (canonBush l))
    split
    · exact hstep.trans (.single (.root _ _))
    · exact hstep

theorem swapEquiv_iff_canonBush_eq (t₁ t₂ : PTree) :
    SwapEquiv t₁ t₂ ↔ canonBush t₁ = canonBush t₂ := by
  constructor
  · exact swapEquiv_preserves_canonBush
  · intro h
    have h1 := swapEquiv_canonBush t₁
    have h2 := swapEquiv_canonBush t₂
    rw [h] at h1
    exact h1.trans h2.symm

theorem mirror_swapEquiv (t : PTree) : SwapEquiv t t.mirror := by
  induction t with
  | leaf _ => exact .refl _
  | node l r ihl ihr =>
    simp only [PTree.mirror]
    exact ((ihl.left r).trans (ihr.right l.mirror)).trans (.single (.root l.mirror r.mirror))

theorem canonBush_mirror (t : PTree) : canonBush t.mirror = canonBush t :=
  (swapEquiv_preserves_canonBush (mirror_swapEquiv t)).symm

/-- Number of symmetric internal vertices (`|Aut(b)| = 2^(symNodes b)`). -/
def symNodes : PTree → Nat
  | .leaf _ => 0
  | .node l r =>
    (if canonBush l == canonBush r then 1 else 0) + symNodes l + symNodes r

/-- Number of asymmetric internal vertices (`|Emb(b)| = 2^(asymNodes b)`). -/
def asymNodes : PTree → Nat
  | .leaf _ => 0
  | .node l r =>
    (if canonBush l == canonBush r then 0 else 1) + asymNodes l + asymNodes r

theorem symNodes_add_asymNodes (t : PTree) : symNodes t + asymNodes t = t.internals := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [symNodes, asymNodes, PTree.internals]
    split <;> omega

theorem symNodes_swapStep {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    symNodes t₁ = symNodes t₂ := by
  induction h with
  | root l r =>
    simp only [symNodes]
    by_cases heq : canonBush l = canonBush r
    · simp [heq]; omega
    · have hne : ¬(canonBush r = canonBush l) := fun h => heq h.symm
      simp [heq, hne]; omega
  | left r hs ih =>
    simp only [symNodes, swapStep_preserves_canonBush hs, ih]
  | right l hs ih =>
    simp only [symNodes, swapStep_preserves_canonBush hs, ih]

theorem asymNodes_swapStep {t₁ t₂ : PTree} (h : SwapStep t₁ t₂) :
    asymNodes t₁ = asymNodes t₂ := by
  have h1 := symNodes_add_asymNodes t₁
  have h2 := symNodes_add_asymNodes t₂
  have hs := symNodes_swapStep h
  have hi := swapStep_preserves_internals h
  omega

theorem asymNodes_eq_of_canonBush_eq {t₁ t₂ : PTree} (h : canonBush t₁ = canonBush t₂) :
    asymNodes t₁ = asymNodes t₂ := by
  have heq : SwapEquiv t₁ t₂ := (swapEquiv_iff_canonBush_eq t₁ t₂).mpr h
  clear h
  induction heq with
  | refl => rfl
  | step hs _ ih => exact (asymNodes_swapStep hs).trans ih

theorem symNodes_eq_of_canonBush_eq {t₁ t₂ : PTree} (h : canonBush t₁ = canonBush t₂) :
    symNodes t₁ = symNodes t₂ := by
  have heq : SwapEquiv t₁ t₂ := (swapEquiv_iff_canonBush_eq t₁ t₂).mpr h
  clear h
  induction heq with
  | refl => rfl
  | step hs _ ih => exact (symNodes_swapStep hs).trans ih

/-- All distinct planar embeddings of the unordered bush represented by `t`. -/
def embeddings : PTree → List PTree
  | .leaf p => [.leaf p]
  | .node l r =>
    let el := embeddings l
    let er := embeddings r
    if canonBush l == canonBush r then
      el.flatMap fun x => el.map fun y => .node x y
    else
      (el.flatMap fun x => er.map fun y => .node x y) ++
      (er.flatMap fun x => el.map fun y => .node x y)

theorem embeddings_length_eq_pow_asym (t : PTree) :
    (embeddings t).length = 2 ^ asymNodes t := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [embeddings, asymNodes]
    split
    · rename_i hbeq
      have heq : canonBush l = canonBush r := beq_iff_eq.mp hbeq
      have hasym : asymNodes l = asymNodes r := asymNodes_eq_of_canonBush_eq heq
      rw [length_flatMap_const (embeddings l) _ (embeddings l).length]
      · rw [ihl, Nat.zero_add, ← hasym, ← Nat.pow_add]
      · intro _ _; rw [List.length_map]
    · rw [List.length_append]
      rw [length_flatMap_const (embeddings l) _ (embeddings r).length (fun _ _ => List.length_map ..)]
      rw [length_flatMap_const (embeddings r) _ (embeddings l).length (fun _ _ => List.length_map ..)]
      rw [ihl, ihr]
      have hpow : 2 ^ (1 + asymNodes l + asymNodes r) =
                  2 * (2 ^ asymNodes l * 2 ^ asymNodes r) := by
        rw [Nat.add_assoc, Nat.pow_add, Nat.pow_one, Nat.pow_add]
      rw [hpow, Nat.mul_comm (2 ^ asymNodes r) (2 ^ asymNodes l), Nat.two_mul]

/-- Exact Feynman symmetry-factor / orbit-stabilizer cardinality identity:
    `|Emb(b)| * |Aut(b)| = 2^(Ω(n) - 1)`. -/
theorem feynman_symmetry_factor_identity (t : PTree) :
    (embeddings t).length * 2 ^ symNodes t = 2 ^ t.internals := by
  rw [embeddings_length_eq_pow_asym, ← Nat.pow_add, Nat.add_comm, symNodes_add_asymNodes]

theorem mem_embeddings_swapEquiv {t u : PTree} (hu : u ∈ embeddings t) :
    SwapEquiv t u := by
  induction t generalizing u with
  | leaf p =>
    simp only [embeddings, List.mem_singleton] at hu
    subst hu; exact .refl _
  | node l r ihl ihr =>
    simp only [embeddings] at hu
    split at hu
    · rename_i hbeq
      have heq : canonBush l = canonBush r := beq_iff_eq.mp hbeq
      have hlr : SwapEquiv l r := (swapEquiv_iff_canonBush_eq l r).mpr heq
      simp only [List.mem_flatMap, List.mem_map] at hu
      rcases hu with ⟨x, hx, y, hy, rfl⟩
      exact ((ihl hx).left r).trans ((hlr.symm.trans (ihl hy)).right x)
    · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hu
      rcases hu with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩
      · exact ((ihl hx).left r).trans ((ihr hy).right x)
      · exact (SwapEquiv.single (.root l r)).trans (((ihr hx).left l).trans ((ihl hy).right x))

theorem swapEquiv_mem_embeddings {t u : PTree} (h : SwapEquiv t u) :
    u ∈ embeddings t := by
  have hcb : canonBush t = canonBush u := swapEquiv_preserves_canonBush h
  clear h
  induction t generalizing u with
  | leaf p =>
    cases u with
    | leaf q =>
      simp only [canonBush] at hcb
      injection hcb with hpq; subst hpq
      simp [embeddings]
    | node _ _ =>
      simp only [canonBush] at hcb
      split at hcb <;> cases hcb
  | node l r ihl ihr =>
    cases u with
    | leaf _ =>
      simp only [canonBush] at hcb
      split at hcb <;> cases hcb
    | node lu ru =>
      simp only [canonBush] at hcb
      have hmatch : (canonBush l = canonBush lu ∧ canonBush r = canonBush ru) ∨
                    (canonBush l = canonBush ru ∧ canonBush r = canonBush lu) := by
        split at hcb <;> split at hcb <;> injection hcb with h1 h2
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
      simp only [embeddings]
      split
      · rename_i hbeq
        have hlr : canonBush l = canonBush r := beq_iff_eq.mp hbeq
        simp only [List.mem_flatMap, List.mem_map]
        rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lu, ihl h1, ru, ihl (hlr.trans h2), rfl⟩
        · exact ⟨lu, ihl (hlr.trans h2), ru, ihl h1, rfl⟩
      · simp only [List.mem_append, List.mem_flatMap, List.mem_map]
        rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨lu, ihl h1, ru, ihr h2, rfl⟩
        · exact Or.inr ⟨lu, ihr h2, ru, ihl h1, rfl⟩

theorem mem_embeddings_iff (t u : PTree) :
    u ∈ embeddings t ↔ canonBush t = canonBush u := by
  constructor
  · intro hu; exact swapEquiv_preserves_canonBush (mem_embeddings_swapEquiv hu)
  · intro h; exact swapEquiv_mem_embeddings ((swapEquiv_iff_canonBush_eq t u).mpr h)

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) {xs : List α} (h : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    rcases h with ⟨hnot, hxs⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs⟩
    intro hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have hxy : y = x := hinj y x heq
    subst hxy
    exact hnot hy

private theorem nodup_prod_node {xs ys : List PTree} (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun x => ys.map fun y => PTree.node x y).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hx
    rcases hx with ⟨hxnot, hxs⟩
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hxs, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => by injection h) hy
    · intro a ha b hb heq
      subst heq
      simp only [List.mem_map] at ha
      simp only [List.mem_flatMap, List.mem_map] at hb
      rcases ha with ⟨y₁, _, rfl⟩
      rcases hb with ⟨x₂, hx₂, y₂, _, hnode⟩
      injection hnode with hxx _
      subst hxx
      exact hxnot hx₂

/-- `embeddings t` is an exact duplicate-free enumeration of the swap-orbit of `t`. -/
theorem embeddings_nodup (t : PTree) : (embeddings t).Nodup := by
  induction t with
  | leaf _ => simp [embeddings]
  | node l r ihl ihr =>
    simp only [embeddings]
    split
    · exact nodup_prod_node ihl ihl
    · rename_i hneq
      have hne : canonBush l ≠ canonBush r := by
        intro heq; exact hneq (beq_iff_eq.mpr heq)
      rw [List.nodup_append]
      refine ⟨nodup_prod_node ihl ihr, nodup_prod_node ihr ihl, ?_⟩
      intro a ha b hb heq
      subst heq
      simp only [List.mem_flatMap, List.mem_map] at ha hb
      rcases ha with ⟨x₁, hx₁, y₁, _, rfl⟩
      rcases hb with ⟨x₂, hx₂, y₂, _, hnode⟩
      injection hnode with hxx _
      have h1 : canonBush l = canonBush x₁ := (mem_embeddings_iff l x₁).mp hx₁
      have h2 : canonBush r = canonBush x₂ := (mem_embeddings_iff r x₂).mp hx₂
      rw [hxx] at h2
      exact hne (h1.trans h2.symm)

theorem embeddings_perm_of_canonBush_eq {t₁ t₂ : PTree} (h : canonBush t₁ = canonBush t₂) :
    (embeddings t₁).Perm (embeddings t₂) := by
  rw [List.perm_ext_iff_of_nodup (embeddings_nodup t₁) (embeddings_nodup t₂)]
  intro u
  rw [mem_embeddings_iff, mem_embeddings_iff, h]

/-- Mirror reflection induces an exact involution (permutation) on every bush fiber `Emb(b)`. -/
theorem embeddings_map_mirror_perm (t : PTree) :
    ((embeddings t).map PTree.mirror).Perm (embeddings t) := by
  have hnd_map : ((embeddings t).map PTree.mirror).Nodup :=
    nodup_map_of_inj (fun a b h => by
      have h2 := congrArg PTree.mirror h
      simpa [PTree.mirror_involutive] using h2) (embeddings_nodup t)
  rw [List.perm_ext_iff_of_nodup hnd_map (embeddings_nodup t)]
  intro u
  constructor
  · intro hu
    simp only [List.mem_map] at hu
    rcases hu with ⟨v, hv, rfl⟩
    rw [mem_embeddings_iff, canonBush_mirror]
    exact (mem_embeddings_iff t v).mp hv
  · intro hu
    simp only [List.mem_map]
    refine ⟨u.mirror, ?_, u.mirror_involutive⟩
    rw [mem_embeddings_iff, canonBush_mirror]
    exact (mem_embeddings_iff t u).mp hu

/-- **Mirror-Odd Orbit Sum (`odd_mirror_orthog_bush`):**
    Any mirror-odd state (`f(mirror(τ)) = -f(τ)`) has identically ZERO sum (hence zero
    average) on EVERY swap-orbit / unordered bush fiber `Emb(b)` — underpinning
    `Π f = 0` and therefore `Δ_odd ≥ 2λ`! -/
theorem odd_mirror_orthog_bush (t : PTree) (f : PTree → Int)
    (hodd : ∀ u, f u.mirror = -f u) :
    intListSum ((embeddings t).map f) = 0 := by
  have hperm : (((embeddings t).map PTree.mirror).map f).Perm ((embeddings t).map f) :=
    (embeddings_map_mirror_perm t).map f
  have hsum : intListSum (((embeddings t).map PTree.mirror).map f) =
              intListSum ((embeddings t).map f) :=
    intListSum_perm hperm
  rw [List.map_map] at hsum
  have hneg : intListSum ((embeddings t).map (f ∘ PTree.mirror)) =
              -intListSum ((embeddings t).map f) := by
    have hc : intListSum ((embeddings t).map (f ∘ PTree.mirror)) =
              intListSum (((embeddings t).map f).map Neg.neg) := by
      rw [List.map_map]
      apply intListSum_map_congr
      intro u _
      exact hodd u
    rw [hc, intListSum_neg]
  omega

/-- **Mirror-Odd Orthogonality to Bush-Constant Functions (`odd_mirror_orthog_bush_inner`):**
    Every mirror-odd function `f` is strictly orthogonal in `ℓ²(T_n)` to every
    bush-constant function `g ∈ ker(L_σ)` on every bush fiber `Emb(b)`. -/
theorem odd_mirror_orthog_bush_inner (t : PTree) (f g : PTree → Int)
    (hodd : ∀ u, f u.mirror = -f u)
    (hbush : ∀ u v, SwapEquiv u v → g u = g v) :
    intListSum ((embeddings t).map fun u => g u * f u) = 0 := by
  have hcongr :
      intListSum ((embeddings t).map fun u => g u * f u) =
      intListSum (((embeddings t).map f).map fun x => g t * x) := by
    rw [List.map_map]
    apply intListSum_map_congr
    intro u hu
    simp only [Function.comp_apply]
    rw [hbush t u (mem_embeddings_swapEquiv hu)]
  rw [hcongr, intListSum_mul_left, odd_mirror_orthog_bush t f hodd, Int.mul_zero]

/-- Normalized bush-fiber average of any mirror-odd function over an `EntropyField` vanishes identically. -/
theorem odd_mirror_orthog_bush_field (F : EntropyField) (t : PTree) (f : PTree → F.R)
    (hodd : ∀ u, f u.mirror = F.neg (f u)) :
    F.div (efSum F ((embeddings t).map f)) (F.ofNat (embeddings t).length) = F.zero := by
  have hperm_sum : ∀ {xs ys : List F.R}, xs.Perm ys → efSum F xs = efSum F ys := by
    intro xs ys hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [efSum, ih]
    | swap x y l =>
      simp only [efSum]
      rw [← F.add_assoc, F.add_comm y x, F.add_assoc]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hsum : efSum F (((embeddings t).map PTree.mirror).map f) =
              efSum F ((embeddings t).map f) :=
    hperm_sum ((embeddings_map_mirror_perm t).map f)
  rw [List.map_map] at hsum
  have hneg : efSum F ((embeddings t).map (f ∘ PTree.mirror)) =
              F.neg (efSum F ((embeddings t).map f)) := by
    rw [← efSum_neg, List.map_map]
    apply efSum_map_congr
    intro u _
    exact hodd u
  rw [hneg] at hsum
  -- S = -S ⇒ 2 * S = 0 ⇒ S = 0 (since 2 is positive in EntropyField!)
  let S := efSum F ((embeddings t).map f)
  have hsumS : F.neg S = S := hsum
  have h2S : F.mul (F.ofNat 2) S = F.zero := by
    have h2def : F.ofNat 2 = F.add F.one F.one := by simp [EntropyField.ofNat, F.zero_add]
    rw [h2def, F.add_mul, F.one_mul]
    calc F.add S S = F.add S (F.neg S) := by rw [hsumS]
      _ = F.zero := F.add_neg_cancel S
  have hS0 : S = F.zero := by
    apply F.mul_left_cancel_of_pos (F.pos_ofNat (n := 2) (by omega))
    rw [h2S, F.mul_zero]
  change F.div S (F.ofNat (embeddings t).length) = F.zero
  rw [hS0]
  unfold EntropyField.div
  exact F.zero_mul _

/-! ## Section 4: Exact Bush-Quotient NNI Orbit Identity (Theorem `thm:bush_nni`) -/

/-- **Four-Orientation Child-Bijection (`nni_four_orientation_identity`):**
    Around any internal edge `(u, v)` with subtrees `a, b` at `v` and sibling `c` at `u`,
    among the 4 planar child orientations:
      1. `⟨⟨a, b⟩, c⟩ → ⟨a, ⟨b, c⟩⟩`  (bush `{a, {b, c}}`)
      2. `⟨⟨b, a⟩, c⟩ → ⟨b, ⟨a, c⟩⟩`  (bush `{b, {a, c}}`)
      3. `⟨c, ⟨a, b⟩⟩ → ⟨⟨c, a⟩, b⟩`  (bush `{b, {a, c}}`)
      4. `⟨c, ⟨b, a⟩⟩ → ⟨⟨c, b⟩, a⟩`  (bush `{a, {b, c}}`)
    EXACTLY 2 rotate to `{a, {b, c}}` and EXACTLY 2 rotate to `{b, {a, c}}`! -/
theorem nni_four_orientation_identity (a b c : PTree) :
    canonBush (.node (.node c b) a) = canonBush (.node a (.node b c)) ∧
    canonBush (.node (.node c a) b) = canonBush (.node b (.node a c)) := by
  constructor
  · calc canonBush (.node (.node c b) a)
        = canonBush (.node a (.node c b)) := canonBush_node_comm _ _
      _ = canonBush (.node a (.node b c)) := canonBush_node_congr rfl (canonBush_node_comm c b)
  · calc canonBush (.node (.node c a) b)
        = canonBush (.node b (.node c a)) := canonBush_node_comm _ _
      _ = canonBush (.node b (.node a c)) := canonBush_node_congr rfl (canonBush_node_comm c a)

/-- All `2^(t.internals)` planar vertex-orientation assignments of a fixed skeleton `t`
    (counted with multiplicity `|Aut(b)| = 2^(symNodes t)` per embedding). -/
def allOrientations : PTree → List PTree
  | .leaf p => [.leaf p]
  | .node l r =>
    let ol := allOrientations l
    let or_ := allOrientations r
    (ol.flatMap fun x => or_.map fun y => .node x y) ++
    (or_.flatMap fun x => ol.map fun y => .node x y)

theorem allOrientations_length (t : PTree) :
    (allOrientations t).length = 2 ^ t.internals := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [allOrientations, PTree.internals, List.length_append]
    rw [length_flatMap_const (allOrientations l) _ (allOrientations r).length (fun _ _ => List.length_map ..)]
    rw [length_flatMap_const (allOrientations r) _ (allOrientations l).length (fun _ _ => List.length_map ..)]
    rw [ihl, ihr]
    have hpow : 2 ^ (1 + l.internals + r.internals) = 2 * (2 ^ l.internals * 2 ^ r.internals) := by
      rw [Nat.add_assoc, Nat.pow_add, Nat.pow_one, Nat.pow_add]
    rw [hpow, Nat.mul_comm (2 ^ r.internals) (2 ^ l.internals), Nat.two_mul]

theorem mem_allOrientations_canonBush {t u : PTree} (hu : u ∈ allOrientations t) :
    canonBush u = canonBush t := by
  induction t generalizing u with
  | leaf p =>
    simp only [allOrientations, List.mem_singleton] at hu
    subst hu; rfl
  | node l r ihl ihr =>
    simp only [allOrientations, List.mem_append, List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩
    · exact canonBush_node_congr (ihl hx) (ihr hy)
    · exact (canonBush_node_comm x y).trans (canonBush_node_congr (ihl hy) (ihr hx))

/-- **Feynman Orbit-Stabilizer Group-Average Identity (`orbit_stabilizer_sum_identity`):**
    For EVERY tree `t` and EVERY observable `f : PTree → Int`:
      `|Aut(b)| * ∑_{τ ∈ Emb(b)} f(τ) = ∑_{g ∈ (ℤ/2)^{k-1}} f(g · t)`. -/
theorem orbit_stabilizer_sum_identity (t : PTree) (f : PTree → Int) :
    ((2 ^ symNodes t : Nat) : Int) * intListSum ((embeddings t).map f) =
    intListSum ((allOrientations t).map f) := by
  induction t generalizing f with
  | leaf p =>
    simp [symNodes, embeddings, allOrientations, intListSum]
  | node l r ihl ihr =>
    -- Expand RHS = sum over (ol × or) + sum over (or × ol)
    have hRHS :
        intListSum ((allOrientations (.node l r)).map f) =
        intListSum ((allOrientations l).map fun x =>
          intListSum ((allOrientations r).map fun y => f (.node x y))) +
        intListSum ((allOrientations r).map fun x =>
          intListSum ((allOrientations l).map fun y => f (.node x y))) := by
      simp only [allOrientations, List.map_append, intListSum_append]
      congr 1
      · rw [intListSum_flatMap]
        apply intListSum_map_congr; intro x _; rw [List.map_map]; rfl
      · rw [intListSum_flatMap]
        apply intListSum_map_congr; intro x _; rw [List.map_map]; rfl
    have hHalf1 :
        intListSum ((allOrientations l).map fun x =>
          intListSum ((allOrientations r).map fun y => f (.node x y))) =
        ((2 ^ (symNodes l + symNodes r) : Nat) : Int) *
        intListSum ((embeddings l).map fun x =>
          intListSum ((embeddings r).map fun y => f (.node x y))) := by
      have hinner :
          intListSum ((allOrientations l).map fun x =>
            intListSum ((allOrientations r).map fun y => f (.node x y))) =
          intListSum ((allOrientations l).map fun x =>
            ((2 ^ symNodes r : Nat) : Int) * intListSum ((embeddings r).map fun y => f (.node x y))) := by
        apply intListSum_map_congr; intro x _; exact (ihr fun y => f (.node x y)).symm
      rw [hinner]
      have hpull :
          intListSum ((allOrientations l).map fun x =>
            ((2 ^ symNodes r : Nat) : Int) * intListSum ((embeddings r).map fun y => f (.node x y))) =
          ((2 ^ symNodes r : Nat) : Int) *
          intListSum ((allOrientations l).map fun x => intListSum ((embeddings r).map fun y => f (.node x y))) := by
        rw [← intListSum_mul_left, List.map_map]; rfl
      rw [hpull, ← ihl (fun x => intListSum ((embeddings r).map fun y => f (.node x y)))]
      rw [Nat.pow_add, Int.natCast_mul]
      grind
    have hHalf2 :
        intListSum ((allOrientations r).map fun x =>
          intListSum ((allOrientations l).map fun y => f (.node x y))) =
        ((2 ^ (symNodes l + symNodes r) : Nat) : Int) *
        intListSum ((embeddings r).map fun x =>
          intListSum ((embeddings l).map fun y => f (.node x y))) := by
      have hinner :
          intListSum ((allOrientations r).map fun x =>
            intListSum ((allOrientations l).map fun y => f (.node x y))) =
          intListSum ((allOrientations r).map fun x =>
            ((2 ^ symNodes l : Nat) : Int) * intListSum ((embeddings l).map fun y => f (.node x y))) := by
        apply intListSum_map_congr; intro x _; exact (ihl fun y => f (.node x y)).symm
      rw [hinner]
      have hpull :
          intListSum ((allOrientations r).map fun x =>
            ((2 ^ symNodes l : Nat) : Int) * intListSum ((embeddings l).map fun y => f (.node x y))) =
          ((2 ^ symNodes l : Nat) : Int) *
          intListSum ((allOrientations r).map fun x => intListSum ((embeddings l).map fun y => f (.node x y))) := by
        rw [← intListSum_mul_left, List.map_map]; rfl
      rw [hpull, ← ihr (fun x => intListSum ((embeddings l).map fun y => f (.node x y)))]
      rw [Nat.pow_add, Int.natCast_mul]
      grind
    rw [hRHS, hHalf1, hHalf2]
    simp only [symNodes, embeddings]
    split
    · rename_i hbeq
      have hlr : canonBush l = canonBush r := beq_iff_eq.mp hbeq
      have hperm := embeddings_perm_of_canonBush_eq hlr
      have hsame1 :
          intListSum ((embeddings l).map fun x =>
            intListSum ((embeddings r).map fun y => f (.node x y))) =
          intListSum ((embeddings l).map fun x =>
            intListSum ((embeddings l).map fun y => f (.node x y))) := by
        apply intListSum_map_congr
        intro x _
        exact (intListSum_perm (hperm.map fun y => f (.node x y))).symm
      have hsame2 :
          intListSum ((embeddings r).map fun x =>
            intListSum ((embeddings l).map fun y => f (.node x y))) =
          intListSum ((embeddings l).map fun x =>
            intListSum ((embeddings l).map fun y => f (.node x y))) :=
        (intListSum_perm (hperm.map fun x => intListSum ((embeddings l).map fun y => f (.node x y)))).symm
      rw [hsame1, hsame2, intListSum_flatMap]
      have hflat :
          intListSum ((embeddings l).map fun x => intListSum (((embeddings l).map fun y => PTree.node x y).map f)) =
          intListSum ((embeddings l).map fun x => intListSum ((embeddings l).map fun y => f (.node x y))) := by
        apply intListSum_map_congr; intro x _; rw [List.map_map]; rfl
      rw [hflat]
      have hpow : 2 ^ (1 + symNodes l + symNodes r) = 2 * 2 ^ (symNodes l + symNodes r) := by
        rw [Nat.add_assoc, Nat.pow_add, Nat.pow_one]
      rw [hpow, Int.natCast_mul]
      grind
    · rw [List.map_append, intListSum_append, intListSum_flatMap, intListSum_flatMap]
      have hflat1 :
          intListSum ((embeddings l).map fun x => intListSum (((embeddings r).map fun y => PTree.node x y).map f)) =
          intListSum ((embeddings l).map fun x => intListSum ((embeddings r).map fun y => f (.node x y))) := by
        apply intListSum_map_congr; intro x _; rw [List.map_map]; rfl
      have hflat2 :
          intListSum ((embeddings r).map fun x => intListSum (((embeddings l).map fun y => PTree.node x y).map f)) =
          intListSum ((embeddings r).map fun x => intListSum ((embeddings l).map fun y => f (.node x y))) := by
        apply intListSum_map_congr; intro x _; rw [List.map_map]; rfl
      rw [hflat1, hflat2, Nat.zero_add, Int.mul_add]

/-- Root-left planar rotation neighbors (length 1 if left child is internal, else 0). -/
def rotRootL (l r : PTree) : List PTree :=
  match l with
  | .node a b => [.node a (.node b r)]
  | .leaf _ => []

/-- Root-right planar rotation neighbors (length 1 if right child is internal, else 0). -/
def rotRootR (l r : PTree) : List PTree :=
  match r with
  | .node b c => [.node (.node l b) c]
  | .leaf _ => []

/-- All `k - 2` planar rotation neighbors of a tree `t` (edges of the Associahedron `L_α`). -/
def rotNeighbors : PTree → List PTree
  | .leaf _ => []
  | .node l r =>
    rotRootL l r ++ rotRootR l r ++
    (rotNeighbors l).map (fun l' => .node l' r) ++
    (rotNeighbors r).map (fun r' => .node l r')

theorem rotNeighbors_length (t : PTree) : (rotNeighbors t).length = t.internals - 1 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [rotNeighbors, List.length_append, List.length_map, ihl, ihr, PTree.internals]
    cases l <;> cases r <;> simp [rotRootL, rotRootR, PTree.internals] <;> omega

/-- Root-left NNI neighbors (both NNI rearrangements across the root-to-left internal edge). -/
def nniRootL (l r : PTree) : List PTree :=
  match l with
  | .node a b => [.node a (.node b r), .node b (.node a r)]
  | .leaf _ => []

/-- Root-right NNI neighbors (both NNI rearrangements across the root-to-right internal edge). -/
def nniRootR (l r : PTree) : List PTree :=
  match r with
  | .node b c => [.node (.node l b) c, .node (.node l c) b]
  | .leaf _ => []

/-- All `2(k - 2)` Nearest-Neighbor Interchange (NNI) outcomes across every internal edge of `t`. -/
def nniNeighbors : PTree → List PTree
  | .leaf _ => []
  | .node l r =>
    nniRootL l r ++ nniRootR l r ++
    (nniNeighbors l).map (fun l' => .node l' r) ++
    (nniNeighbors r).map (fun r' => .node l r')

theorem nniNeighbors_length (t : PTree) : (nniNeighbors t).length = 2 * (t.internals - 1) := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [nniNeighbors, List.length_append, List.length_map, ihl, ihr, PTree.internals]
    cases l <;> cases r <;> simp [nniRootL, nniRootR, PTree.internals] <;> omega

/-- Planar Pachner rotation Laplacian `(L_α φ)(τ) = ∑_{τ' ∼_rot τ} (φ(τ) - φ(τ'))`. -/
def rotLaplacian (φ : PTree → Int) (t : PTree) : Int :=
  intListSum ((rotNeighbors t).map fun u => φ t - φ u)

/-- Unordered bush NNI Laplacian `(L_NNI φ)(b) = ∑_{u ∈ NNI(b)} (φ(b) - φ(u))`. -/
def nniLaplacian (φ : PTree → Int) (t : PTree) : Int :=
  intListSum ((nniNeighbors t).map fun u => φ t - φ u)

/-- Key 4-orientation sum lemma for an internal edge incident to the root. -/
private theorem sum_rotRootL_add_rotRootR (u v : PTree) (φ : PTree → Int)
    (hφ : ∀ t₁ t₂, canonBush t₁ = canonBush t₂ → φ t₁ = φ t₂) :
    2 * (intListSum ((allOrientations u).map fun x =>
           intListSum ((allOrientations v).map fun y => intListSum ((rotRootL x y).map φ))) +
         intListSum ((allOrientations v).map fun y =>
           intListSum ((allOrientations u).map fun x => intListSum ((rotRootR y x).map φ)))) =
    ((2 ^ (1 + u.internals + v.internals) : Nat) : Int) * intListSum ((nniRootL u v).map φ) := by
  cases u with
  | leaf p =>
    simp only [allOrientations, List.map_cons, List.map_nil, rotRootL, rotRootR, nniRootL,
               intListSum, Int.add_zero]
    rw [intListSum_map_const]
    simp
  | node a b =>
    -- Expand allOrientations (node a b) = (oa × ob) ++ (ob × oa)
    let Φ₁ := φ (.node a (.node b v))
    let Φ₂ := φ (.node b (.node a v))
    have hconst : ∀ (xs ys : List PTree) (c : Int) (g : PTree → PTree → Int),
        (∀ x ∈ xs, ∀ y ∈ ys, g x y = c) →
        intListSum (xs.map fun x => intListSum (ys.map fun y => g x y)) =
        ((xs.length * ys.length : Nat) : Int) * c := by
      intro xs ys c g hg
      have h1 : intListSum (xs.map fun x => intListSum (ys.map fun y => g x y)) =
                intListSum (xs.map fun _ => (ys.length : Int) * c) := by
        apply intListSum_map_congr
        intro x hx
        rw [intListSum_map_congr ys (g x) (fun _ => c) (fun y hy => hg x hx y hy), intListSum_map_const]
      rw [h1, intListSum_map_const, Int.natCast_mul, Int.mul_assoc]
    have hL :
        intListSum ((allOrientations (.node a b)).map fun x =>
          intListSum ((allOrientations v).map fun y => intListSum ((rotRootL x y).map φ))) =
        ((2 ^ (a.internals + b.internals + v.internals) : Nat) : Int) * (Φ₁ + Φ₂) := by
      simp only [allOrientations, List.map_append, intListSum_append, intListSum_flatMap]
      have h1 :
          intListSum ((allOrientations a).map fun xa =>
            intListSum (((allOrientations b).map fun xb => PTree.node xa xb).map fun x =>
              intListSum ((allOrientations v).map fun y => intListSum ((rotRootL x y).map φ)))) =
          ((2 ^ (a.internals + b.internals + v.internals) : Nat) : Int) * Φ₁ := by
        have hstep :
            intListSum ((allOrientations a).map fun xa =>
              intListSum (((allOrientations b).map fun xb => PTree.node xa xb).map fun x =>
                intListSum ((allOrientations v).map fun y => intListSum ((rotRootL x y).map φ)))) =
            intListSum ((allOrientations a).map fun xa =>
              intListSum ((allOrientations b).map fun xb =>
                ((2 ^ v.internals : Nat) : Int) * Φ₁)) := by
          apply intListSum_map_congr; intro xa hxa
          rw [List.map_map]
          apply intListSum_map_congr; intro xb hxb
          simp only [Function.comp_apply, rotRootL, List.map_cons, List.map_nil, intListSum, Int.add_zero]
          have hvy : intListSum ((allOrientations v).map fun y => φ (.node xa (.node xb y))) =
                     intListSum ((allOrientations v).map fun _ => Φ₁) := by
            apply intListSum_map_congr; intro y hy
            apply hφ
            exact canonBush_node_congr (mem_allOrientations_canonBush hxa)
                    (canonBush_node_congr (mem_allOrientations_canonBush hxb)
                                          (mem_allOrientations_canonBush hy))
          rw [hvy, intListSum_map_const, allOrientations_length]
        rw [hstep, hconst _ _ (((2 ^ v.internals : Nat) : Int) * Φ₁) _ (fun _ _ _ _ => rfl)]
        rw [allOrientations_length, allOrientations_length, Nat.pow_add, Nat.pow_add,
            Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
        grind
      have h2 :
          intListSum ((allOrientations b).map fun xb =>
            intListSum (((allOrientations a).map fun xa => PTree.node xb xa).map fun x =>
              intListSum ((allOrientations v).map fun y => intListSum ((rotRootL x y).map φ)))) =
          ((2 ^ (a.internals + b.internals + v.internals) : Nat) : Int) * Φ₂ := by
        have hstep :
            intListSum ((allOrientations b).map fun xb =>
              intListSum (((allOrientations a).map fun xa => PTree.node xb xa).map fun x =>
                intListSum ((allOrientations v).map fun y => intListSum ((rotRootL x y).map φ)))) =
            intListSum ((allOrientations b).map fun xb =>
              intListSum ((allOrientations a).map fun xa =>
                ((2 ^ v.internals : Nat) : Int) * Φ₂)) := by
          apply intListSum_map_congr; intro xb hxb
          rw [List.map_map]
          apply intListSum_map_congr; intro xa hxa
          simp only [Function.comp_apply, rotRootL, List.map_cons, List.map_nil, intListSum, Int.add_zero]
          have hvy : intListSum ((allOrientations v).map fun y => φ (.node xb (.node xa y))) =
                     intListSum ((allOrientations v).map fun _ => Φ₂) := by
            apply intListSum_map_congr; intro y hy
            apply hφ
            exact canonBush_node_congr (mem_allOrientations_canonBush hxb)
                    (canonBush_node_congr (mem_allOrientations_canonBush hxa)
                                          (mem_allOrientations_canonBush hy))
          rw [hvy, intListSum_map_const, allOrientations_length]
        rw [hstep, hconst _ _ (((2 ^ v.internals : Nat) : Int) * Φ₂) _ (fun _ _ _ _ => rfl)]
        rw [allOrientations_length, allOrientations_length, Nat.pow_add, Nat.pow_add,
            Int.natCast_mul, Int.natCast_mul]
        grind
      rw [h1, h2, ← Int.mul_add]
    have hR :
        intListSum ((allOrientations v).map fun y =>
          intListSum ((allOrientations (.node a b)).map fun x => intListSum ((rotRootR y x).map φ))) =
        ((2 ^ (a.internals + b.internals + v.internals) : Nat) : Int) * (Φ₂ + Φ₁) := by
      have hinner :
          intListSum ((allOrientations v).map fun y =>
            intListSum ((allOrientations (.node a b)).map fun x => intListSum ((rotRootR y x).map φ))) =
          intListSum ((allOrientations v).map fun _ =>
            ((2 ^ (a.internals + b.internals) : Nat) : Int) * (Φ₂ + Φ₁)) := by
        apply intListSum_map_congr; intro y hy
        simp only [allOrientations, List.map_append, intListSum_append, intListSum_flatMap]
        have h1 :
            intListSum ((allOrientations a).map fun xa =>
              intListSum (((allOrientations b).map fun xb => PTree.node xa xb).map fun x =>
                intListSum ((rotRootR y x).map φ))) =
            ((2 ^ (a.internals + b.internals) : Nat) : Int) * Φ₂ := by
          have hs :
              intListSum ((allOrientations a).map fun xa =>
                intListSum (((allOrientations b).map fun xb => PTree.node xa xb).map fun x =>
                  intListSum ((rotRootR y x).map φ))) =
              intListSum ((allOrientations a).map fun xa =>
                intListSum ((allOrientations b).map fun _ => Φ₂)) := by
            apply intListSum_map_congr; intro xa hxa
            rw [List.map_map]
            apply intListSum_map_congr; intro xb hxb
            simp only [Function.comp_apply, rotRootR, List.map_cons, List.map_nil, intListSum, Int.add_zero]
            apply hφ
            calc canonBush (.node (.node y xa) xb)
                = canonBush (.node (.node v a) b) :=
                  canonBush_node_congr (canonBush_node_congr (mem_allOrientations_canonBush hy)
                                                             (mem_allOrientations_canonBush hxa))
                                       (mem_allOrientations_canonBush hxb)
              _ = canonBush (.node b (.node a v)) := (nni_four_orientation_identity a b v).2
          rw [hs, hconst _ _ Φ₂ _ (fun _ _ _ _ => rfl), allOrientations_length,
              allOrientations_length, Nat.pow_add]
        have h2 :
            intListSum ((allOrientations b).map fun xb =>
              intListSum (((allOrientations a).map fun xa => PTree.node xb xa).map fun x =>
                intListSum ((rotRootR y x).map φ))) =
            ((2 ^ (a.internals + b.internals) : Nat) : Int) * Φ₁ := by
          have hs :
              intListSum ((allOrientations b).map fun xb =>
                intListSum (((allOrientations a).map fun xa => PTree.node xb xa).map fun x =>
                  intListSum ((rotRootR y x).map φ))) =
              intListSum ((allOrientations b).map fun xb =>
                intListSum ((allOrientations a).map fun _ => Φ₁)) := by
            apply intListSum_map_congr; intro xb hxb
            rw [List.map_map]
            apply intListSum_map_congr; intro xa hxa
            simp only [Function.comp_apply, rotRootR, List.map_cons, List.map_nil, intListSum, Int.add_zero]
            apply hφ
            calc canonBush (.node (.node y xb) xa)
                = canonBush (.node (.node v b) a) :=
                  canonBush_node_congr (canonBush_node_congr (mem_allOrientations_canonBush hy)
                                                             (mem_allOrientations_canonBush hxb))
                                       (mem_allOrientations_canonBush hxa)
              _ = canonBush (.node a (.node b v)) := (nni_four_orientation_identity a b v).1
          rw [hs, hconst _ _ Φ₁ _ (fun _ _ _ _ => rfl), allOrientations_length,
              allOrientations_length, Nat.mul_comm, Nat.pow_add]
        rw [h1, h2, ← Int.mul_add]
      rw [hinner, intListSum_map_const, allOrientations_length, Nat.pow_add, Int.natCast_mul]
      grind
    rw [hL, hR]
    simp only [nniRootL, List.map_cons, List.map_nil, intListSum, Int.add_zero, PTree.internals]
    have hpow : 2 ^ (1 + (1 + a.internals + b.internals) + v.internals) =
                4 * 2 ^ (a.internals + b.internals + v.internals) := by
      have hexp : 1 + (1 + a.internals + b.internals) + v.internals =
                  2 + (a.internals + b.internals + v.internals) := by omega
      rw [hexp, Nat.pow_add]
    rw [hpow, Int.natCast_mul]
    grind

/-- Exact orientation-averaged rotation-to-NNI identity across ALL `2^(t.internals)` orientations. -/
theorem allOrientations_rotNeighbors_eq_nni (t : PTree) (φ : PTree → Int)
    (hφ : ∀ t₁ t₂, canonBush t₁ = canonBush t₂ → φ t₁ = φ t₂) :
    2 * intListSum ((allOrientations t).map fun τ => intListSum ((rotNeighbors τ).map φ)) =
    ((2 ^ t.internals : Nat) : Int) * intListSum ((nniNeighbors t).map φ) := by
  induction t generalizing φ with
  | leaf p =>
    simp [allOrientations, rotNeighbors, nniNeighbors, intListSum]
  | node l r ihl ihr =>
    -- Split the sum over allOrientations (node l r) = (ol × or) ++ (or × ol) into 4 pieces
    have hsplit_rot : ∀ x y : PTree,
        intListSum ((rotNeighbors (.node x y)).map φ) =
        intListSum ((rotRootL x y).map φ) +
        intListSum ((rotRootR x y).map φ) +
        intListSum ((rotNeighbors x).map fun x' => φ (.node x' y)) +
        intListSum ((rotNeighbors y).map fun y' => φ (.node x y')) := by
      intro x y
      simp only [rotNeighbors, List.map_append, intListSum_append, List.map_map]
      rfl
    have hadd_sum : ∀ {α : Type} (xs : List α) (f g : α → Int),
        intListSum (xs.map fun x => f x + g x) =
        intListSum (xs.map f) + intListSum (xs.map g) := by
      intro α xs f g
      induction xs with
      | nil => simp [intListSum]
      | cons x xs ihx => simp only [List.map_cons, intListSum, ihx]; omega
    have hswap_nested : ∀ (xs ys : List PTree) (g : PTree → PTree → Int),
        intListSum (xs.map fun x => intListSum (ys.map fun y => g x y)) =
        intListSum (ys.map fun y => intListSum (xs.map fun x => g x y)) := by
      intro xs ys g
      induction xs with
      | nil =>
        simp only [List.map_nil, intListSum]
        rw [intListSum_map_const, Int.mul_zero]
      | cons x xs ihx =>
        simp only [List.map_cons, intListSum, ihx]
        rw [← hadd_sum ys (fun y => g x y)]
    -- Expand LHS over (ol × or) and (or × ol)
    have hLHS_expand :
        intListSum ((allOrientations (.node l r)).map fun τ => intListSum ((rotNeighbors τ).map φ)) =
        (intListSum ((allOrientations l).map fun x =>
           intListSum ((allOrientations r).map fun y => intListSum ((rotRootL x y).map φ))) +
         intListSum ((allOrientations r).map fun y =>
           intListSum ((allOrientations l).map fun x => intListSum ((rotRootR y x).map φ)))) +
        (intListSum ((allOrientations r).map fun y =>
           intListSum ((allOrientations l).map fun x => intListSum ((rotRootL y x).map φ))) +
         intListSum ((allOrientations l).map fun x =>
           intListSum ((allOrientations r).map fun y => intListSum ((rotRootR x y).map φ)))) +
        2 * intListSum ((allOrientations r).map fun y =>
              intListSum ((allOrientations l).map fun x =>
                intListSum ((rotNeighbors x).map fun x' => φ (.node x' y)))) +
        2 * intListSum ((allOrientations l).map fun x =>
              intListSum ((allOrientations r).map fun y =>
                intListSum ((rotNeighbors y).map fun y' => φ (.node x y')))) := by
      have hhalf : ∀ (xs ys : List PTree),
          intListSum ((xs.flatMap fun x => ys.map fun y => PTree.node x y).map fun τ =>
            intListSum ((rotNeighbors τ).map φ)) =
          intListSum (xs.map fun x => intListSum (ys.map fun y => intListSum ((rotRootL x y).map φ))) +
          intListSum (xs.map fun x => intListSum (ys.map fun y => intListSum ((rotRootR x y).map φ))) +
          intListSum (xs.map fun x => intListSum (ys.map fun y =>
            intListSum ((rotNeighbors x).map fun x' => φ (.node x' y)))) +
          intListSum (xs.map fun x => intListSum (ys.map fun y =>
            intListSum ((rotNeighbors y).map fun y' => φ (.node x y')))) := by
        intro xs ys
        rw [intListSum_flatMap]
        have hstep :
            intListSum (xs.map fun x => intListSum ((ys.map fun y => PTree.node x y).map fun τ =>
              intListSum ((rotNeighbors τ).map φ))) =
            intListSum (xs.map fun x =>
              intListSum (ys.map fun y => intListSum ((rotRootL x y).map φ)) +
              intListSum (ys.map fun y => intListSum ((rotRootR x y).map φ)) +
              intListSum (ys.map fun y => intListSum ((rotNeighbors x).map fun x' => φ (.node x' y))) +
              intListSum (ys.map fun y => intListSum ((rotNeighbors y).map fun y' => φ (.node x y')))) := by
          apply intListSum_map_congr; intro x _
          rw [List.map_map]
          have hc :
              intListSum (ys.map ((fun τ => intListSum ((rotNeighbors τ).map φ)) ∘ fun y => PTree.node x y)) =
              intListSum (ys.map fun y =>
                intListSum ((rotRootL x y).map φ) +
                intListSum ((rotRootR x y).map φ) +
                intListSum ((rotNeighbors x).map fun x' => φ (.node x' y)) +
                intListSum ((rotNeighbors y).map fun y' => φ (.node x y'))) := by
            apply intListSum_map_congr; intro y _; exact hsplit_rot x y
          rw [hc, hadd_sum, hadd_sum, hadd_sum]
        rw [hstep, hadd_sum, hadd_sum, hadd_sum]
      simp only [allOrientations, List.map_append, intListSum_append]
      rw [hhalf (allOrientations l) (allOrientations r), hhalf (allOrientations r) (allOrientations l)]
      have hcommL :
          intListSum ((allOrientations r).map fun y =>
            intListSum ((allOrientations l).map fun x =>
              intListSum ((rotNeighbors x).map fun x' => φ (.node y x')))) =
          intListSum ((allOrientations r).map fun y =>
            intListSum ((allOrientations l).map fun x =>
              intListSum ((rotNeighbors x).map fun x' => φ (.node x' y)))) := by
        apply intListSum_map_congr; intro y _
        apply intListSum_map_congr; intro x _
        apply intListSum_map_congr; intro x' _
        exact hφ _ _ (canonBush_node_comm y x')
      have hcommR :
          intListSum ((allOrientations r).map fun y =>
            intListSum ((allOrientations l).map fun x =>
              intListSum ((rotNeighbors y).map fun y' => φ (.node y' x)))) =
          intListSum ((allOrientations l).map fun x =>
            intListSum ((allOrientations r).map fun y =>
              intListSum ((rotNeighbors y).map fun y' => φ (.node x y')))) := by
        rw [hswap_nested (allOrientations r) (allOrientations l)]
        apply intListSum_map_congr; intro x _
        apply intListSum_map_congr; intro y _
        apply intListSum_map_congr; intro y' _
        exact hφ _ _ (canonBush_node_comm y' x)
      have hswapL := hswap_nested (allOrientations l) (allOrientations r)
        (fun x y => intListSum ((rotNeighbors x).map fun x' => φ (.node x' y)))
      rw [hcommL, hcommR, hswapL]
      omega
    -- Term 1: Root-left NNI
    have hT1 := sum_rotRootL_add_rotRootR l r φ hφ
    -- Term 2: Root-right NNI (using symmetry nniRootR l r ~ nniRootL r l)
    have hT2_base := sum_rotRootL_add_rotRootR r l φ hφ
    have hT2_nni : intListSum ((nniRootL r l).map φ) = intListSum ((nniRootR l r).map φ) := by
      cases r with
      | leaf _ => rfl
      | node b c =>
        simp only [nniRootL, nniRootR, List.map_cons, List.map_nil, intListSum, Int.add_zero]
        have heq1 : φ (.node b (.node c l)) = φ (.node (.node l c) b) :=
          hφ _ _ (nni_four_orientation_identity b c l).1.symm
        have heq2 : φ (.node c (.node b l)) = φ (.node (.node l b) c) :=
          hφ _ _ (nni_four_orientation_identity b c l).2.symm
        rw [heq1, heq2, Int.add_comm]
    rw [hT2_nni] at hT2_base
    have hexp_comm : 1 + r.internals + l.internals = 1 + l.internals + r.internals := by omega
    rw [hexp_comm] at hT2_base
    -- Term 3: Subtree rotations inside `l` via IH `ihl`
    have hT3 :
        2 * (2 * intListSum ((allOrientations r).map fun y =>
               intListSum ((allOrientations l).map fun x =>
                 intListSum ((rotNeighbors x).map fun x' => φ (.node x' y))))) =
        ((2 ^ (1 + l.internals + r.internals) : Nat) : Int) *
        intListSum ((nniNeighbors l).map fun l' => φ (.node l' r)) := by
      have hinner :
          intListSum ((allOrientations r).map fun y =>
            2 * intListSum ((allOrientations l).map fun x =>
              intListSum ((rotNeighbors x).map fun x' => φ (.node x' y)))) =
          intListSum ((allOrientations r).map fun _ =>
            ((2 ^ l.internals : Nat) : Int) * intListSum ((nniNeighbors l).map fun l' => φ (.node l' r))) := by
        apply intListSum_map_congr; intro y hy
        have hψ : ∀ t₁ t₂, canonBush t₁ = canonBush t₂ → φ (.node t₁ y) = φ (.node t₂ y) :=
          fun t₁ t₂ ht => hφ _ _ (canonBush_node_congr ht rfl)
        rw [ihl (fun z => φ (.node z y)) hψ]
        congr 1
        apply intListSum_map_congr; intro l' _
        exact hφ _ _ (canonBush_node_congr rfl (mem_allOrientations_canonBush hy))
      have hpull :
          2 * intListSum ((allOrientations r).map fun y =>
            intListSum ((allOrientations l).map fun x =>
              intListSum ((rotNeighbors x).map fun x' => φ (.node x' y)))) =
          intListSum ((allOrientations r).map fun y =>
            2 * intListSum ((allOrientations l).map fun x =>
              intListSum ((rotNeighbors x).map fun x' => φ (.node x' y)))) := by
        rw [← intListSum_mul_left, List.map_map]; rfl
      rw [hpull, hinner, intListSum_map_const, allOrientations_length]
      have hpow : 2 ^ (1 + l.internals + r.internals) = 2 * (2 ^ r.internals * 2 ^ l.internals) := by
        rw [Nat.add_assoc, Nat.pow_add, Nat.pow_one, Nat.pow_add, Nat.mul_comm (2 ^ l.internals)]
      rw [hpow, Int.natCast_mul, Int.natCast_mul]
      grind
    -- Term 4: Subtree rotations inside `r` via IH `ihr`
    have hT4 :
        2 * (2 * intListSum ((allOrientations l).map fun x =>
               intListSum ((allOrientations r).map fun y =>
                 intListSum ((rotNeighbors y).map fun y' => φ (.node x y'))))) =
        ((2 ^ (1 + l.internals + r.internals) : Nat) : Int) *
        intListSum ((nniNeighbors r).map fun r' => φ (.node l r')) := by
      have hinner :
          intListSum ((allOrientations l).map fun x =>
            2 * intListSum ((allOrientations r).map fun y =>
              intListSum ((rotNeighbors y).map fun y' => φ (.node x y')))) =
          intListSum ((allOrientations l).map fun _ =>
            ((2 ^ r.internals : Nat) : Int) * intListSum ((nniNeighbors r).map fun r' => φ (.node l r'))) := by
        apply intListSum_map_congr; intro x hx
        have hψ : ∀ t₁ t₂, canonBush t₁ = canonBush t₂ → φ (.node x t₁) = φ (.node x t₂) :=
          fun t₁ t₂ ht => hφ _ _ (canonBush_node_congr rfl ht)
        rw [ihr (fun z => φ (.node x z)) hψ]
        congr 1
        apply intListSum_map_congr; intro r' _
        exact hφ _ _ (canonBush_node_congr (mem_allOrientations_canonBush hx) rfl)
      have hpull :
          2 * intListSum ((allOrientations l).map fun x =>
            intListSum ((allOrientations r).map fun y =>
              intListSum ((rotNeighbors y).map fun y' => φ (.node x y')))) =
          intListSum ((allOrientations l).map fun x =>
            2 * intListSum ((allOrientations r).map fun y =>
              intListSum ((rotNeighbors y).map fun y' => φ (.node x y')))) := by
        rw [← intListSum_mul_left, List.map_map]; rfl
      rw [hpull, hinner, intListSum_map_const, allOrientations_length]
      have hpow : 2 ^ (1 + l.internals + r.internals) = 2 * (2 ^ l.internals * 2 ^ r.internals) := by
        rw [Nat.add_assoc, Nat.pow_add, Nat.pow_one, Nat.pow_add]
      rw [hpow, Int.natCast_mul, Int.natCast_mul]
      grind
    -- Combine all 4 terms!
    rw [hLHS_expand]
    simp only [PTree.internals, nniNeighbors, List.map_append, intListSum_append, List.map_map]
    have hcompL : (φ ∘ fun l' => PTree.node l' r) = (fun l' => φ (.node l' r)) := rfl
    have hcompR : (φ ∘ fun r' => PTree.node l r') = (fun r' => φ (.node l r')) := rfl
    rw [hcompL, hcompR]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, hT1, hT2_base, hT3, hT4]
    grind

/-- **Cleared Bush-Quotient NNI Orbit Identity (`bush_nni_orbit_identity`):**
    For EVERY prime-leaf tree `t` (with arbitrary symmetric or asymmetric nodes!) and
    EVERY bush-invariant observable `φ ∈ ker(L_σ)`:
      `2 * ∑_{τ ∈ Emb(b)} (L_α φ)(τ) = |Emb(b)| * (L_NNI φ)(b)`,
    equivalently `(P_0 L_α P_0 φ)(b) = (1/2) (L_NNI φ)(b)` with exact Feynman stationary
    measure `|Emb(b)| = 2^(Ω(n) - 1) / |Aut(b)|` (underpinning Theorem `thm:bush_nni`)! -/
theorem bush_nni_orbit_identity (t : PTree) (φ : PTree → Int)
    (hφ : ∀ t₁ t₂, canonBush t₁ = canonBush t₂ → φ t₁ = φ t₂) :
    2 * intListSum ((embeddings t).map (rotLaplacian φ)) =
    ((embeddings t).length : Int) * nniLaplacian φ t := by
  -- Step 1: Derive the neighbor-sum identity over `embeddings t` by cancelling `2^(symNodes t)`!
  have hnbr :
      2 * intListSum ((embeddings t).map fun τ => intListSum ((rotNeighbors τ).map φ)) =
      ((embeddings t).length : Int) * intListSum ((nniNeighbors t).map φ) := by
    have h1 := orbit_stabilizer_sum_identity t (fun τ => intListSum ((rotNeighbors τ).map φ))
    have h2 := allOrientations_rotNeighbors_eq_nni t φ hφ
    have h3 := feynman_symmetry_factor_identity t
    have hpos : (0 : Int) < ((2 ^ symNodes t : Nat) : Int) := by
      have hp : 0 < 2 ^ symNodes t := Nat.pow_pos (by omega)
      omega
    have hmul :
        ((2 ^ symNodes t : Nat) : Int) *
          (2 * intListSum ((embeddings t).map fun τ => intListSum ((rotNeighbors τ).map φ))) =
        ((2 ^ symNodes t : Nat) : Int) *
          (((embeddings t).length : Int) * intListSum ((nniNeighbors t).map φ)) := by
      calc ((2 ^ symNodes t : Nat) : Int) *
             (2 * intListSum ((embeddings t).map fun τ => intListSum ((rotNeighbors τ).map φ)))
          = 2 * (((2 ^ symNodes t : Nat) : Int) *
              intListSum ((embeddings t).map fun τ => intListSum ((rotNeighbors τ).map φ))) := by grind
        _ = 2 * intListSum ((allOrientations t).map fun τ => intListSum ((rotNeighbors τ).map φ)) := by rw [h1]
        _ = ((2 ^ t.internals : Nat) : Int) * intListSum ((nniNeighbors t).map φ) := h2
        _ = (((embeddings t).length * 2 ^ symNodes t : Nat) : Int) * intListSum ((nniNeighbors t).map φ) := by rw [← h3]
        _ = ((2 ^ symNodes t : Nat) : Int) *
              (((embeddings t).length : Int) * intListSum ((nniNeighbors t).map φ)) := by
            rw [Int.natCast_mul]; grind
    exact Int.eq_of_mul_eq_mul_left (by omega) hmul
  -- Step 2: Expand `rotLaplacian` and `nniLaplacian` into degree * φ(t) - neighbor_sum
  have hsub_sum : ∀ (xs : List PTree) (c : Int),
      intListSum (xs.map fun u => c - φ u) = (xs.length : Int) * c - intListSum (xs.map φ) := by
    intro xs c
    induction xs with
    | nil => simp [intListSum]
    | cons x xs ihx =>
      simp only [List.map_cons, intListSum, ihx, List.length_cons, Int.natCast_add, Int.natCast_one]
      grind
  have hrot_exp :
      intListSum ((embeddings t).map (rotLaplacian φ)) =
      ((embeddings t).length : Int) * (((t.internals - 1 : Nat) : Int) * φ t) -
      intListSum ((embeddings t).map fun τ => intListSum ((rotNeighbors τ).map φ)) := by
    have hterm :
        intListSum ((embeddings t).map (rotLaplacian φ)) =
        intListSum ((embeddings t).map fun τ =>
          (((t.internals - 1 : Nat) : Int) * φ t) - intListSum ((rotNeighbors τ).map φ)) := by
      apply intListSum_map_congr
      intro τ hτ
      unfold rotLaplacian
      rw [hsub_sum, rotNeighbors_length]
      have hsw : SwapEquiv t τ := mem_embeddings_swapEquiv hτ
      have hint : τ.internals = t.internals := (swapEquiv_preserves_internals hsw).symm
      rw [hint, hφ τ t (swapEquiv_preserves_canonBush hsw).symm]
    rw [hterm]
    -- Split sum of (const - g τ)
    have hsplit : ∀ (xs : List PTree) (c : Int) (g : PTree → Int),
        intListSum (xs.map fun x => c - g x) = (xs.length : Int) * c - intListSum (xs.map g) := by
      intro xs c g
      induction xs with
      | nil => simp [intListSum]
      | cons x xs ihx =>
        simp only [List.map_cons, intListSum, ihx, List.length_cons, Int.natCast_add, Int.natCast_one]
        grind
    exact hsplit (embeddings t) (((t.internals - 1 : Nat) : Int) * φ t)
      (fun τ => intListSum ((rotNeighbors τ).map φ))
  have hnni_exp :
      nniLaplacian φ t =
      ((2 * (t.internals - 1) : Nat) : Int) * φ t - intListSum ((nniNeighbors t).map φ) := by
    unfold nniLaplacian
    rw [hsub_sum, nniNeighbors_length]
  rw [hrot_exp, hnni_exp, Int.mul_sub, hnbr, Int.natCast_mul]
  grind

/-- **Corollary (`bush_nni_feynman_weighted`):**
    Multiplying `bush_nni_orbit_identity` by `|Aut(b)| = 2^(symNodes b)` exhibits the
    exact Feynman weight `1 / |Aut(b)|`:
      `2 * |Aut(b)| * ∑_{τ ∈ Emb(b)} (L_α φ)(τ) = 2^(Ω(n) - 1) * (L_NNI φ)(b)`. -/
theorem bush_nni_feynman_weighted (t : PTree) (φ : PTree → Int)
    (hφ : ∀ t₁ t₂, canonBush t₁ = canonBush t₂ → φ t₁ = φ t₂) :
    2 * ((2 ^ symNodes t : Nat) : Int) * intListSum ((embeddings t).map (rotLaplacian φ)) =
    ((2 ^ t.internals : Nat) : Int) * nniLaplacian φ t := by
  have h1 := bush_nni_orbit_identity t φ hφ
  have h2 := feynman_symmetry_factor_identity t
  calc 2 * ((2 ^ symNodes t : Nat) : Int) * intListSum ((embeddings t).map (rotLaplacian φ))
      = ((2 ^ symNodes t : Nat) : Int) * (2 * intListSum ((embeddings t).map (rotLaplacian φ))) := by grind
    _ = ((2 ^ symNodes t : Nat) : Int) * (((embeddings t).length : Int) * nniLaplacian φ t) := by rw [h1]
    _ = (((embeddings t).length * 2 ^ symNodes t : Nat) : Int) * nniLaplacian φ t := by
        rw [Int.natCast_mul]; grind
    _ = ((2 ^ t.internals : Nat) : Int) * nniLaplacian φ t := by rw [h2]

end PrimeLeaf2
