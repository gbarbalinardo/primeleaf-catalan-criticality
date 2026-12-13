import PrimeLeaf2Lean.Basic

namespace PrimeLeaf2

/-!
# Entanglement: Hypergeometric Root-Cut Factorization, Shannon Chain Rule,
and Finite-M Catalan–Stirling Telescoping

Finite algebraic and telescoping ingredients supporting Section 2
(`thm:hypergeom`, `lem:telescoping`) of Paper 2
(*Catalan Criticality in the Prime-Leaf Tree Gas*).
Analytic limits, divisor/Schmidt identifications, and real-number `Real.log`
instantiation are proved on paper.
-/

/-! ## Section 1: Abstract `EntropyField` (Commutative Ring with `Pos`, Inverses on `Pos`, & Logarithm) -/

/-- Abstract commutative ring equipped with a positivity predicate `Pos`,
    multiplicative inverses on `Pos` elements, and a multiplicative-to-additive
    logarithm `log` (satisfied by `ℝ` with `Pos x := (0 < x)` and `log := Real.log`). -/
structure EntropyField where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  inv : R → R
  Pos : R → Prop
  log : R → R
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  sub_eq_add_neg : ∀ x y, sub x y = add x (neg y)
  add_neg_cancel : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  zero_mul : ∀ x, mul zero x = zero
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  pos_one : Pos one
  pos_add : ∀ x y, Pos x → Pos y → Pos (add x y)
  pos_mul : ∀ x y, Pos x → Pos y → Pos (mul x y)
  pos_inv : ∀ x, Pos x → Pos (inv x)
  mul_inv_cancel : ∀ x, Pos x → mul x (inv x) = one
  log_mul : ∀ x y, Pos x → Pos y → log (mul x y) = add (log x) (log y)

namespace EntropyField

/-- Division `x / y := x * y⁻¹` in an `EntropyField`. -/
def div (F : EntropyField) (x y : F.R) : F.R := F.mul x (F.inv y)

/-- Natural-number embedding `n ↦ n · 1` into an `EntropyField`. -/
def ofNat (F : EntropyField) : Nat → F.R
  | 0 => F.zero
  | n + 1 => F.add (F.ofNat n) F.one

theorem zero_add (F : EntropyField) (x : F.R) : F.add F.zero x = x := by
  rw [F.add_comm, F.add_zero]

theorem neg_add_cancel (F : EntropyField) (x : F.R) : F.add (F.neg x) x = F.zero := by
  rw [F.add_comm, F.add_neg_cancel]

theorem mul_one (F : EntropyField) (x : F.R) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

theorem mul_zero (F : EntropyField) (x : F.R) : F.mul x F.zero = F.zero := by
  rw [F.mul_comm, F.zero_mul]

theorem add_mul (F : EntropyField) (x y z : F.R) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm z x, F.mul_comm z y]

theorem eq_neg_of_add_eq_zero (F : EntropyField) {x y : F.R} (h : F.add x y = F.zero) :
    y = F.neg x := by
  calc y = F.add F.zero y := (F.zero_add y).symm
    _ = F.add (F.add (F.neg x) x) y := by rw [F.neg_add_cancel]
    _ = F.add (F.neg x) (F.add x y) := F.add_assoc _ _ _
    _ = F.add (F.neg x) F.zero := by rw [h]
    _ = F.neg x := F.add_zero _

theorem neg_zero (F : EntropyField) : F.neg F.zero = F.zero :=
  (F.eq_neg_of_add_eq_zero (F.add_zero F.zero)).symm

theorem neg_neg (F : EntropyField) (x : F.R) : F.neg (F.neg x) = x :=
  (F.eq_neg_of_add_eq_zero (F.neg_add_cancel x)).symm

theorem neg_add (F : EntropyField) (x y : F.R) :
    F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
  symm
  apply F.eq_neg_of_add_eq_zero
  calc F.add (F.add x y) (F.add (F.neg x) (F.neg y))
      = F.add (F.add x (F.neg x)) (F.add y (F.neg y)) := by
        rw [F.add_assoc, ← F.add_assoc y (F.neg x), F.add_comm y (F.neg x),
            F.add_assoc (F.neg x), ← F.add_assoc]
    _ = F.zero := by rw [F.add_neg_cancel, F.add_neg_cancel, F.add_zero]

theorem mul_neg (F : EntropyField) (x y : F.R) :
    F.mul x (F.neg y) = F.neg (F.mul x y) := by
  apply F.eq_neg_of_add_eq_zero
  rw [← F.mul_add, F.add_neg_cancel, F.mul_zero]

theorem neg_mul (F : EntropyField) (x y : F.R) :
    F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem mul_sub (F : EntropyField) (x y z : F.R) :
    F.mul x (F.sub y z) = F.sub (F.mul x y) (F.mul x z) := by
  rw [F.sub_eq_add_neg, F.mul_add, F.mul_neg, ← F.sub_eq_add_neg]

theorem sub_mul (F : EntropyField) (x y z : F.R) :
    F.mul (F.sub x y) z = F.sub (F.mul x z) (F.mul y z) := by
  rw [F.sub_eq_add_neg, F.add_mul, F.neg_mul, ← F.sub_eq_add_neg]

theorem sub_self (F : EntropyField) (x : F.R) : F.sub x x = F.zero := by
  rw [F.sub_eq_add_neg, F.add_neg_cancel]

theorem sub_zero (F : EntropyField) (x : F.R) : F.sub x F.zero = x := by
  rw [F.sub_eq_add_neg, F.neg_zero, F.add_zero]

theorem add_sub_cancel (F : EntropyField) (x y : F.R) : F.sub (F.add x y) y = x := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.add_neg_cancel, F.add_zero]

theorem sub_add_cancel (F : EntropyField) (x y : F.R) : F.add (F.sub x y) y = x := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.neg_add_cancel, F.add_zero]

theorem ofNat_zero (F : EntropyField) : F.ofNat 0 = F.zero := rfl

theorem ofNat_one (F : EntropyField) : F.ofNat 1 = F.one := by
  simp [ofNat, F.zero_add]

theorem ofNat_add (F : EntropyField) (m n : Nat) :
    F.ofNat (m + n) = F.add (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, ofNat, ih, ofNat, F.add_assoc]

theorem ofNat_mul (F : EntropyField) (m n : Nat) :
    F.ofNat (m * n) = F.mul (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, F.ofNat_add, ih, ofNat, F.mul_add, F.mul_one]

theorem pos_ofNat (F : EntropyField) {n : Nat} (hn : 0 < n) : F.Pos (F.ofNat n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [F.ofNat_one]
      exact F.pos_one
    | succ m =>
      rw [ofNat]
      exact F.pos_add _ _ (ih (Nat.succ_pos m)) F.pos_one

theorem inv_mul_cancel (F : EntropyField) {x : F.R} (hx : F.Pos x) :
    F.mul (F.inv x) x = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel x hx]

theorem pos_div (F : EntropyField) {x y : F.R} (hx : F.Pos x) (hy : F.Pos y) :
    F.Pos (F.div x y) :=
  F.pos_mul x (F.inv y) hx (F.pos_inv y hy)

theorem mul_left_cancel_of_pos (F : EntropyField) {a x y : F.R} (ha : F.Pos a)
    (h : F.mul a x = F.mul a y) : x = y := by
  calc x = F.mul F.one x := (F.one_mul x).symm
    _ = F.mul (F.mul (F.inv a) a) x := by rw [F.inv_mul_cancel ha]
    _ = F.mul (F.inv a) (F.mul a x) := F.mul_assoc _ _ _
    _ = F.mul (F.inv a) (F.mul a y) := by rw [h]
    _ = F.mul (F.mul (F.inv a) a) y := (F.mul_assoc _ _ _).symm
    _ = F.mul F.one y := by rw [F.inv_mul_cancel ha]
    _ = y := F.one_mul y

theorem mul_right_cancel_of_pos (F : EntropyField) {a x y : F.R} (ha : F.Pos a)
    (h : F.mul x a = F.mul y a) : x = y := by
  apply F.mul_left_cancel_of_pos ha
  rw [F.mul_comm a x, F.mul_comm a y, h]

theorem div_mul_cancel (F : EntropyField) (x : F.R) {y : F.R} (hy : F.Pos y) :
    F.mul (F.div x y) y = x := by
  unfold div
  rw [F.mul_assoc, F.inv_mul_cancel hy, F.mul_one]

theorem inv_mul (F : EntropyField) {a b : F.R} (ha : F.Pos a) (hb : F.Pos b) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  apply F.mul_left_cancel_of_pos (F.pos_mul a b ha hb)
  rw [F.mul_inv_cancel _ (F.pos_mul a b ha hb)]
  calc F.one = F.mul F.one F.one := (F.one_mul F.one).symm
    _ = F.mul (F.mul a (F.inv a)) (F.mul b (F.inv b)) := by
        rw [F.mul_inv_cancel a ha, F.mul_inv_cancel b hb]
    _ = F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) := by
        rw [F.mul_assoc a (F.inv a), ← F.mul_assoc (F.inv a) b,
            F.mul_comm (F.inv a) b, F.mul_assoc b (F.inv a), ← F.mul_assoc]

theorem div_mul_div (F : EntropyField) (a c : F.R) {b d : F.R} (hb : F.Pos b) (hd : F.Pos d) :
    F.mul (F.div a b) (F.div c d) = F.div (F.mul a c) (F.mul b d) := by
  unfold div
  rw [F.inv_mul hb hd, F.mul_assoc a (F.inv b), ← F.mul_assoc (F.inv b) c,
      F.mul_comm (F.inv b) c, F.mul_assoc c (F.inv b), ← F.mul_assoc]

theorem div_eq_div_of_mul_eq (F : EntropyField) {a b c d : F.R}
    (hb : F.Pos b) (hd : F.Pos d) (h : F.mul a d = F.mul c b) :
    F.div a b = F.div c d := by
  apply F.mul_right_cancel_of_pos (F.pos_mul b d hb hd)
  calc F.mul (F.div a b) (F.mul b d)
      = F.mul (F.mul (F.div a b) b) d := (F.mul_assoc _ _ _).symm
    _ = F.mul a d := by rw [F.div_mul_cancel a hb]
    _ = F.mul c b := h
    _ = F.mul (F.mul (F.div c d) d) b := by rw [F.div_mul_cancel c hd]
    _ = F.mul (F.div c d) (F.mul d b) := F.mul_assoc _ _ _
    _ = F.mul (F.div c d) (F.mul b d) := by rw [F.mul_comm d b]

theorem div_add_div_same (F : EntropyField) (a b c : F.R) :
    F.add (F.div a c) (F.div b c) = F.div (F.add a b) c := by
  unfold div
  rw [F.add_mul]

theorem div_sub_div_same (F : EntropyField) (a b c : F.R) :
    F.sub (F.div a c) (F.div b c) = F.div (F.sub a b) c := by
  unfold div
  rw [F.sub_mul]

theorem div_self (F : EntropyField) {x : F.R} (hx : F.Pos x) :
    F.div x x = F.one := F.mul_inv_cancel x hx

theorem log_one (F : EntropyField) : F.log F.one = F.zero := by
  have h := F.log_mul F.one F.one F.pos_one F.pos_one
  rw [F.one_mul] at h
  have hstep : F.add (F.add (F.log F.one) (F.log F.one)) (F.neg (F.log F.one)) =
               F.add (F.log F.one) (F.neg (F.log F.one)) :=
    congrArg (fun u => F.add u (F.neg (F.log F.one))) h.symm
  rw [F.add_assoc, F.add_neg_cancel, F.add_zero] at hstep
  exact hstep

theorem log_inv (F : EntropyField) {x : F.R} (hx : F.Pos x) :
    F.log (F.inv x) = F.neg (F.log x) := by
  apply F.eq_neg_of_add_eq_zero
  rw [← F.log_mul x (F.inv x) hx (F.pos_inv x hx), F.mul_inv_cancel x hx, F.log_one]

theorem log_div (F : EntropyField) {x y : F.R} (hx : F.Pos x) (hy : F.Pos y) :
    F.log (F.div x y) = F.sub (F.log x) (F.log y) := by
  unfold div
  rw [F.log_mul x (F.inv y) hx (F.pos_inv y hy), F.log_inv hy, ← F.sub_eq_add_neg]

end EntropyField

/-- Sum of a list of elements in an `EntropyField`. -/
def efSum (F : EntropyField) : List F.R → F.R
  | [] => F.zero
  | x :: xs => F.add x (efSum F xs)

/-- Range sum `∑_{i=0}^{n-1} f(i)` in an `EntropyField`. -/
def efSumRange (F : EntropyField) (f : Nat → F.R) : Nat → F.R
  | 0 => F.zero
  | n + 1 => F.add (efSumRange F f n) (f n)

theorem efSum_append (F : EntropyField) (u v : List F.R) :
    efSum F (u ++ v) = F.add (efSum F u) (efSum F v) := by
  induction u with
  | nil => simp [efSum, F.zero_add]
  | cons x xs ih => simp [efSum, ih, F.add_assoc]

theorem efSum_neg (F : EntropyField) (xs : List F.R) :
    efSum F (xs.map F.neg) = F.neg (efSum F xs) := by
  induction xs with
  | nil => simp [efSum, F.neg_zero]
  | cons x xs ih => simp [efSum, ih, F.neg_add]

theorem efSum_mul_left (F : EntropyField) (c : F.R) (xs : List F.R) :
    efSum F (xs.map (F.mul c)) = F.mul c (efSum F xs) := by
  induction xs with
  | nil => simp [efSum, F.mul_zero]
  | cons x xs ih => simp [efSum, ih, F.mul_add]

theorem efSum_mul_right (F : EntropyField) (xs : List F.R) (c : F.R) :
    efSum F (xs.map fun x => F.mul x c) = F.mul (efSum F xs) c := by
  induction xs with
  | nil => simp [efSum, F.zero_mul]
  | cons x xs ih => simp [efSum, ih, F.add_mul]

theorem efSum_map_congr {α : Type} (F : EntropyField) (xs : List α) (f g : α → F.R)
    (h : ∀ x ∈ xs, f x = g x) :
    efSum F (xs.map f) = efSum F (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, efSum]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem efSum_map_add {α : Type} (F : EntropyField) (xs : List α) (f g : α → F.R) :
    efSum F (xs.map fun x => F.add (f x) (g x)) =
    F.add (efSum F (xs.map f)) (efSum F (xs.map g)) := by
  induction xs with
  | nil => simp [efSum, F.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, efSum, ih]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc (g x), F.add_comm (g x) (efSum F (xs.map f)), F.add_assoc]

theorem efSum_flatMap {α β : Type} (F : EntropyField) (xs : List α) (f : α → List β) (g : β → F.R) :
    efSum F ((xs.flatMap f).map g) = efSum F (xs.map fun x => efSum F ((f x).map g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, efSum_append, List.map_cons, efSum, ih]

theorem efSum_replicate (F : EntropyField) (n : Nat) (c : F.R) :
    efSum F (List.replicate n c) = F.mul (F.ofNat n) c := by
  induction n with
  | zero => simp [efSum, EntropyField.ofNat, F.zero_mul]
  | succ k ih =>
    simp only [List.replicate_succ, efSum, ih, EntropyField.ofNat, F.add_mul, F.one_mul, F.add_comm]

theorem efSum_ofNat_map {α : Type} (F : EntropyField) (xs : List α) (f : α → Nat) :
    efSum F (xs.map fun x => F.ofNat (f x)) = F.ofNat (listSum (xs.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, efSum, listSum, ih, F.ofNat_add]

theorem efSumRange_congr (F : EntropyField) {f g : Nat → F.R} {n : Nat}
    (h : ∀ i, i < n → f i = g i) :
    efSumRange F f n = efSumRange F g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [efSumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem efSumRange_add (F : EntropyField) (f g : Nat → F.R) (n : Nat) :
    efSumRange F (fun i => F.add (f i) (g i)) n =
    F.add (efSumRange F f n) (efSumRange F g n) := by
  induction n with
  | zero => simp [efSumRange, F.add_zero]
  | succ k ih =>
    simp only [efSumRange, ih]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc (efSumRange F g k), F.add_comm (efSumRange F g k) (f k), F.add_assoc]

theorem efSumRange_mul_right (F : EntropyField) (f : Nat → F.R) (c : F.R) (n : Nat) :
    efSumRange F (fun i => F.mul (f i) c) n = F.mul (efSumRange F f n) c := by
  induction n with
  | zero => simp [efSumRange, F.zero_mul]
  | succ k ih => simp only [efSumRange, ih, F.add_mul]

theorem efSumRange_eq_efSum_finRange (F : EntropyField) (f : Nat → F.R) (n : Nat) :
    efSumRange F f n = efSum F ((List.finRange n).map fun i => f i.val) := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    -- Shift efSumRange from the left
    have hshift : ∀ (g : Nat → F.R) (m : Nat),
        efSumRange F g (m + 1) = F.add (g 0) (efSumRange F (fun i => g (i + 1)) m) := by
      intro g m
      induction m with
      | zero => simp [efSumRange, F.zero_add, F.add_zero]
      | succ r ihr =>
        simp only [efSumRange] at ihr ⊢
        rw [ihr, F.add_assoc]
    rw [hshift, List.finRange_succ, List.map_cons, efSum, List.map_map]
    congr 1
    have hcomp : ((fun i : Fin (k + 1) => f i.val) ∘ Fin.succ) = (fun i : Fin k => f (i.val + 1)) := by
      funext i; rfl
    rw [hcomp, ih (fun i => f (i + 1))]

/-! ## Section 2: Multiset Exponent Profiles & Hypergeometric Root-Cut Factorization -/

/-- Product of factorials `∏_i a_i!` of an exponent profile. -/
def factProd (xs : List Nat) : Nat := listProd (xs.map factorial)

theorem factProd_pos (xs : List Nat) : 0 < factProd xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    simp only [factProd, List.map_cons, listProd] at ih ⊢
    exact Nat.mul_pos (factorial_pos x) ih

theorem factProd_dvd_factorial_sum (xs : List Nat) :
    factProd xs ∣ factorial (listSum xs) := by
  induction xs with
  | nil => exact ⟨1, rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨choose (x + listSum xs) x * m, ?_⟩
    simp only [factProd, List.map_cons, listProd, listSum]
    have hch := choose_mul_factorial_mul_factorial (n := x + listSum xs) (k := x) (by omega)
    have hsub : x + listSum xs - x = listSum xs := by omega
    rw [hsub] at hch
    calc factorial (x + listSum xs)
        = choose (x + listSum xs) x * factorial x * factorial (listSum xs) := hch.symm
      _ = choose (x + listSum xs) x * factorial x * (factProd xs * m) := by rw [hm]
      _ = factorial x * factProd xs * (choose (x + listSum xs) x * m) := by grind

/-- Multinomial coefficient `(∑ a_i)! / ∏ a_i!`. -/
def multinomial (xs : List Nat) : Nat := factorial (listSum xs) / factProd xs

theorem multinomial_mul_factProd (xs : List Nat) :
    multinomial xs * factProd xs = factorial (listSum xs) := by
  unfold multinomial
  exact Nat.div_mul_cancel (factProd_dvd_factorial_sum xs)

theorem multinomial_pos (xs : List Nat) : 0 < multinomial xs := by
  have h1 := multinomial_mul_factProd xs
  have h2 := factorial_pos (listSum xs)
  match Nat.eq_zero_or_pos (multinomial xs) with
  | Or.inl hz => rw [hz, Nat.zero_mul] at h1; omega
  | Or.inr hp => exact hp

theorem multinomial_singleton (k : Nat) : multinomial [k] = 1 := by
  have h := multinomial_mul_factProd [k]
  simp only [factProd, listSum, listProd, List.map_cons, List.map_nil, Nat.add_zero, Nat.mul_one] at h
  have h1 : multinomial [k] * factorial k = 1 * factorial k := by
    rw [Nat.one_mul]; exact h
  exact Nat.eq_of_mul_eq_mul_right (factorial_pos k) h1

theorem multinomial_ones (k : Nat) : multinomial (List.replicate k 1) = factorial k := by
  have hsum : listSum (List.replicate k 1) = k := by
    induction k with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, listSum, ih]; omega
  have hfp : ∀ m : Nat, factProd (List.replicate m 1) = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      simp only [factProd, List.replicate_succ, List.map_cons, listProd, factorial] at ih ⊢
      rw [ih]
  unfold multinomial
  rw [hsum, hfp k, Nat.div_one]

/-- Planar binary tree fiber degeneracy `g_T(a) = C_{Ω - 1} · (Ω! / ∏ a_i!)`. -/
def treeDeg (xs : List Nat) : Nat := catalan (listSum xs - 1) * multinomial xs

theorem treeDeg_pos (xs : List Nat) : 0 < treeDeg xs :=
  Nat.mul_pos (catalan_pos _) (multinomial_pos xs)

/-- Parent exponent profile `a` extracted from a divisor-pair list `[(a_i, b_i)]`. -/
def profA (profile : List (Nat × Nat)) : List Nat := profile.map Prod.fst

/-- Divisor exponent profile `b` extracted from `[(a_i, b_i)]`. -/
def profB (profile : List (Nat × Nat)) : List Nat := profile.map Prod.snd

/-- Complementary divisor profile `a - b` extracted from `[(a_i, b_i)]`. -/
def profRem (profile : List (Nat × Nat)) : List Nat := profile.map fun p => p.1 - p.2

/-- Product of binomial coefficients `∏_i C(a_i, b_i)` (hypergeometric numerator). -/
def chooseProd (profile : List (Nat × Nat)) : Nat :=
  listProd (profile.map fun p => choose p.1 p.2)

theorem chooseProd_pos (profile : List (Nat × Nat)) (hle : ∀ p ∈ profile, p.2 ≤ p.1) :
    0 < chooseProd profile := by
  induction profile with
  | nil => exact Nat.zero_lt_one
  | cons p tl ih =>
    simp only [chooseProd, List.map_cons, listProd] at ih ⊢
    exact Nat.mul_pos (choose_pos (hle p (by simp))) (ih fun q hq => hle q (by simp [hq]))

theorem sum_profB_add_profRem (profile : List (Nat × Nat)) (hle : ∀ p ∈ profile, p.2 ≤ p.1) :
    listSum (profB profile) + listSum (profRem profile) = listSum (profA profile) := by
  induction profile with
  | nil => rfl
  | cons p tl ih =>
    have hp : p.2 ≤ p.1 := hle p (by simp)
    have htl := ih (fun q hq => hle q (by simp [hq]))
    simp only [profA, profB, profRem, List.map_cons, listSum] at htl ⊢
    omega

theorem chooseProd_mul_factProd (profile : List (Nat × Nat)) (hle : ∀ p ∈ profile, p.2 ≤ p.1) :
    chooseProd profile * factProd (profB profile) * factProd (profRem profile) =
    factProd (profA profile) := by
  induction profile with
  | nil => rfl
  | cons p tl ih =>
    have hp : p.2 ≤ p.1 := hle p (by simp)
    have htl := ih (fun q hq => hle q (by simp [hq]))
    have hch := choose_mul_factorial_mul_factorial hp
    simp only [chooseProd, factProd, profA, profB, profRem, List.map_cons, listProd] at htl ⊢
    calc choose p.1 p.2 * listProd (tl.map fun q => choose q.1 q.2) *
          (factorial p.2 * listProd ((tl.map Prod.snd).map factorial)) *
          (factorial (p.1 - p.2) * listProd ((tl.map fun q => q.1 - q.2).map factorial))
        = (choose p.1 p.2 * factorial p.2 * factorial (p.1 - p.2)) *
          (listProd (tl.map fun q => choose q.1 q.2) *
           listProd ((tl.map Prod.snd).map factorial) *
           listProd ((tl.map fun q => q.1 - q.2).map factorial)) := by grind
      _ = factorial p.1 * listProd ((tl.map Prod.fst).map factorial) := by rw [hch, htl]

/-- **Exact Multinomial–Hypergeometric Factorization (Denominator-Free `Nat` Identity):**
    `M(b) * M(a - b) * C(k, j) = M(a) * ∏_i C(a_i, b_i)`. -/
theorem hypergeom_multinomial_identity (profile : List (Nat × Nat))
    (hle : ∀ p ∈ profile, p.2 ≤ p.1) :
    multinomial (profB profile) * multinomial (profRem profile) *
      choose (listSum (profA profile)) (listSum (profB profile)) =
    multinomial (profA profile) * chooseProd profile := by
  have hsum := sum_profB_add_profRem profile hle
  have hjle : listSum (profB profile) ≤ listSum (profA profile) := by omega
  have hsub : listSum (profA profile) - listSum (profB profile) = listSum (profRem profile) := by omega
  have hch := choose_mul_factorial_mul_factorial hjle
  rw [hsub] at hch
  have hfpA := multinomial_mul_factProd (profA profile)
  have hfpB := multinomial_mul_factProd (profB profile)
  have hfpR := multinomial_mul_factProd (profRem profile)
  have hcp := chooseProd_mul_factProd profile hle
  -- Multiply both sides by factProd (profA profile) > 0:
  apply Nat.eq_of_mul_eq_mul_right (factProd_pos (profA profile))
  calc multinomial (profB profile) * multinomial (profRem profile) *
          choose (listSum (profA profile)) (listSum (profB profile)) * factProd (profA profile)
      = multinomial (profB profile) * multinomial (profRem profile) *
          choose (listSum (profA profile)) (listSum (profB profile)) *
          (chooseProd profile * factProd (profB profile) * factProd (profRem profile)) := by rw [← hcp]
    _ = choose (listSum (profA profile)) (listSum (profB profile)) *
          (multinomial (profB profile) * factProd (profB profile)) *
          (multinomial (profRem profile) * factProd (profRem profile)) *
          chooseProd profile := by grind
    _ = (choose (listSum (profA profile)) (listSum (profB profile)) *
          factorial (listSum (profB profile)) * factorial (listSum (profRem profile))) *
          chooseProd profile := by rw [hfpB, hfpR]
    _ = factorial (listSum (profA profile)) * chooseProd profile := by rw [hch]
    _ = (multinomial (profA profile) * factProd (profA profile)) * chooseProd profile := by rw [← hfpA]
    _ = multinomial (profA profile) * chooseProd profile * factProd (profA profile) := by grind

/-- **Denominator-Free Integer Root-Cut Factorization (`hypergeom_rootCut_factorization_nat`):**
    For EVERY multiset exponent profile `a` and divisor profile `b ≤ a` (with `k = ∑ a_i`, `j = ∑ b_i`):
      `g_T(b) * g_T(a - b) * (C_{k-1} * C(k, j)) = g_T(a) * (C_{j-1} * C_{k-j-1} * ∏_i C(a_i, b_i))`. -/
theorem hypergeom_rootCut_factorization_nat (profile : List (Nat × Nat))
    (hle : ∀ p ∈ profile, p.2 ≤ p.1) :
    let k := listSum (profA profile)
    let j := listSum (profB profile)
    treeDeg (profB profile) * treeDeg (profRem profile) * (catalan (k - 1) * choose k j) =
    treeDeg (profA profile) * (catalan (j - 1) * catalan (k - j - 1) * chooseProd profile) := by
  intro k j
  have hsum := sum_profB_add_profRem profile hle
  have hrem : listSum (profRem profile) = k - j := by omega
  have hmult := hypergeom_multinomial_identity profile hle
  unfold treeDeg
  rw [hrem]
  change (catalan (j - 1) * multinomial (profB profile)) *
         (catalan (k - j - 1) * multinomial (profRem profile)) *
         (catalan (k - 1) * choose k j) =
         (catalan (k - 1) * multinomial (profA profile)) *
         (catalan (j - 1) * catalan (k - j - 1) * chooseProd profile)
  calc (catalan (j - 1) * multinomial (profB profile)) *
         (catalan (k - j - 1) * multinomial (profRem profile)) *
         (catalan (k - 1) * choose k j)
      = catalan (k - 1) * catalan (j - 1) * catalan (k - j - 1) *
          (multinomial (profB profile) * multinomial (profRem profile) * choose k j) := by grind
    _ = catalan (k - 1) * catalan (j - 1) * catalan (k - j - 1) *
          (multinomial (profA profile) * chooseProd profile) := by rw [hmult]
    _ = (catalan (k - 1) * multinomial (profA profile)) *
          (catalan (j - 1) * catalan (k - j - 1) * chooseProd profile) := by grind

/-- **Exact `EntropyField` Root-Cut Factorization (`hypergeom_rootCut_factorization`):**
    Over ANY `EntropyField`, the root-cut probability `p_a(b) = g_T(b) g_T(a - b) / g_T(a)`
    factorizes identically as Catalan bosonic root-split probability times hypergeometric weight:
      `p_a(b) = (C_{j-1} C_{k-j-1} / C_{k-1}) * (∏_i C(a_i, b_i) / C(k, j))`. -/
theorem hypergeom_rootCut_factorization (F : EntropyField) (profile : List (Nat × Nat))
    (hle : ∀ p ∈ profile, p.2 ≤ p.1) :
    let k := listSum (profA profile)
    let j := listSum (profB profile)
    F.div (F.mul (F.ofNat (treeDeg (profB profile))) (F.ofNat (treeDeg (profRem profile))))
          (F.ofNat (treeDeg (profA profile))) =
    F.mul (F.div (F.mul (F.ofNat (catalan (j - 1))) (F.ofNat (catalan (k - j - 1))))
                 (F.ofNat (catalan (k - 1))))
          (F.div (F.ofNat (chooseProd profile)) (F.ofNat (choose k j))) := by
  intro k j
  have hsum := sum_profB_add_profRem profile hle
  have hjle : j ≤ k := by omega
  have hpos_degA : F.Pos (F.ofNat (treeDeg (profA profile))) := F.pos_ofNat (treeDeg_pos _)
  have hpos_cat : F.Pos (F.ofNat (catalan (k - 1))) := F.pos_ofNat (catalan_pos _)
  have hpos_ch : F.Pos (F.ofNat (choose k j)) := F.pos_ofNat (choose_pos hjle)
  rw [F.div_mul_div _ _ hpos_cat hpos_ch]
  apply F.div_eq_div_of_mul_eq hpos_degA (F.pos_mul _ _ hpos_cat hpos_ch)
  rw [← F.ofNat_mul, ← F.ofNat_mul, ← F.ofNat_mul,
      ← F.ofNat_mul, ← F.ofNat_mul, ← F.ofNat_mul]
  exact congrArg F.ofNat ((hypergeom_rootCut_factorization_nat profile hle).trans (Nat.mul_comm _ _))

/-- Logarithmic companion of `hypergeom_rootCut_factorization`:
    `log p_a(b) = log p_j^{bos} + log h_a(b | j)`. -/
theorem hypergeom_rootCut_log_factorization (F : EntropyField) (profile : List (Nat × Nat))
    (hle : ∀ p ∈ profile, p.2 ≤ p.1) :
    let k := listSum (profA profile)
    let j := listSum (profB profile)
    F.log (F.div (F.mul (F.ofNat (treeDeg (profB profile))) (F.ofNat (treeDeg (profRem profile))))
                 (F.ofNat (treeDeg (profA profile)))) =
    F.add
      (F.log (F.div (F.mul (F.ofNat (catalan (j - 1))) (F.ofNat (catalan (k - j - 1))))
                    (F.ofNat (catalan (k - 1)))))
      (F.log (F.div (F.ofNat (chooseProd profile)) (F.ofNat (choose k j)))) := by
  intro k j
  have hsum := sum_profB_add_profRem profile hle
  have hjle : j ≤ k := by omega
  rw [hypergeom_rootCut_factorization F profile hle]
  apply F.log_mul
  · exact F.pos_div (F.pos_mul _ _ (F.pos_ofNat (catalan_pos _)) (F.pos_ofNat (catalan_pos _)))
                    (F.pos_ofNat (catalan_pos _))
  · exact F.pos_div (F.pos_ofNat (chooseProd_pos profile hle)) (F.pos_ofNat (choose_pos hjle))

/-- Enumerate all divisor sub-profiles `(a_i, b_i)` with `0 ≤ b_i ≤ a_i` and `∑ b_i = j`. -/
def subProfiles : List Nat → Nat → List (List (Nat × Nat))
  | [], 0 => [[]]
  | [], _ + 1 => []
  | a :: rest, j =>
    (List.finRange (j + 1)).flatMap fun b =>
      if b.val ≤ a then
        (subProfiles rest (j - b.val)).map fun tl => (a, b.val) :: tl
      else
        []

theorem subProfiles_valid {as : List Nat} {j : Nat} {prof : List (Nat × Nat)}
    (hmem : prof ∈ subProfiles as j) :
    (∀ p ∈ prof, p.2 ≤ p.1) ∧ profA prof = as ∧ listSum (profB prof) = j := by
  induction as generalizing j prof with
  | nil =>
    cases j with
    | zero =>
      simp only [subProfiles, List.mem_singleton] at hmem
      subst hmem; exact ⟨fun _ h => by simp at h, rfl, rfl⟩
    | succ _ => simp [subProfiles] at hmem
  | cons a rest ih =>
    simp only [subProfiles, List.mem_flatMap] at hmem
    rcases hmem with ⟨b, _, hbranch⟩
    split at hbranch
    · rename_i hle
      simp only [List.mem_map] at hbranch
      rcases hbranch with ⟨tl, htl, rfl⟩
      rcases ih htl with ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hle
        · exact h1 p hp'
      · simp [profA]; exact h2
      · simp only [profB, List.map_cons, listSum]
        unfold profB at h3
        rw [h3]
        have hb : b.val ≤ j := by omega
        omega
    · simp at hbranch

/-- **Multiset Hypergeometric Normalization (Multi-Pile Vandermonde Identity):**
    `∑_{b ≤ a, ∑ b_i = j} ∏_i C(a_i, b_i) = C(∑ a_i, j)`.
    Guarantees that the conditional hypergeometric weights `h_a(b | j)` sum to `1`! -/
theorem multiset_hypergeom_normalization (as : List Nat) (j : Nat) :
    listSum ((subProfiles as j).map chooseProd) = choose (listSum as) j := by
  induction as generalizing j with
  | nil =>
    cases j with
    | zero => rfl
    | succ _ => rfl
  | cons a rest ih =>
    simp only [subProfiles, listSum]
    have hflat :
        listSum (((List.finRange (j + 1)).flatMap fun b =>
          if b.val ≤ a then (subProfiles rest (j - b.val)).map fun tl => (a, b.val) :: tl else []).map chooseProd) =
        listSum ((List.finRange (j + 1)).map fun b =>
          choose a b.val * choose (listSum rest) (j - b.val)) := by
      have hfm : ∀ {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat),
          listSum ((xs.flatMap f).map g) = listSum (xs.map fun x => listSum ((f x).map g)) := by
        intro α β xs f g
        induction xs with
        | nil => rfl
        | cons x xs ihx => simp [List.flatMap_cons, List.map_append, listSum_append, listSum, ihx]
      rw [hfm]
      apply listSum_map_congr
      intro b _
      split
      · rw [List.map_map]
        have hcomp : (chooseProd ∘ fun tl => (a, b.val) :: tl) =
                     (fun tl => choose a b.val * chooseProd tl) := by
          funext tl; rfl
        rw [hcomp]
        change listSum ((subProfiles rest (j - b.val)).map ((fun x => choose a b.val * x) ∘ chooseProd)) = _
        rw [← List.map_map, listSum_mul_left, ih (j - b.val)]
      · rename_i hnot
        have hlt : a < b.val := by omega
        simp [listSum, choose_eq_zero_of_lt hlt]
    rw [hflat, vandermonde_choose]

/-! ## Section 3: Exact Shannon-Entropy Chain Rule & Squarefree Specialization -/

/-- Shannon entropy `H(p) = -∑_i p_i log(p_i)` over an `EntropyField`. -/
def shannonEntropy (F : EntropyField) (ps : List F.R) : F.R :=
  F.neg (efSum F (ps.map fun p => F.mul p (F.log p)))

/-- **Theorem 2.1 (`entanglement_chain_rule` — Abstract Grouped Shannon Chain Rule):**
    For ANY grouped probability distribution `{(p_j, [h_{j,b}])}` with positive weights
    and normalized inner fibers (`∑_b h_{j,b} = 1`), the joint Shannon entropy decomposes as:
      `H(p ⊗ h) = H(p) + ∑_j p_j H(h_j)`. -/
theorem entanglement_chain_rule (F : EntropyField) (groups : List (F.R × List F.R))
    (hpos_outer : ∀ g ∈ groups, F.Pos g.1)
    (hpos_inner : ∀ g ∈ groups, ∀ h ∈ g.2, F.Pos h)
    (hnorm_inner : ∀ g ∈ groups, efSum F g.2 = F.one) :
    shannonEntropy F (groups.flatMap fun g => g.2.map (F.mul g.1)) =
    F.add (shannonEntropy F (groups.map Prod.fst))
          (efSum F (groups.map fun g => F.mul g.1 (shannonEntropy F g.2))) := by
  unfold shannonEntropy
  rw [efSum_flatMap]
  -- Simplify each inner group sum: ∑_h (p*h) log(p*h) = p log p + p * ∑_h h log h
  have hgroup : ∀ g ∈ groups,
      efSum F ((g.2.map (F.mul g.1)).map fun q => F.mul q (F.log q)) =
      F.add (F.mul g.1 (F.log g.1))
            (F.mul g.1 (efSum F (g.2.map fun h => F.mul h (F.log h)))) := by
    intro g hg
    have hp : F.Pos g.1 := hpos_outer g hg
    rw [List.map_map]
    have hcongr :
        efSum F (g.2.map ((fun q => F.mul q (F.log q)) ∘ F.mul g.1)) =
        efSum F (g.2.map fun h =>
          F.add (F.mul h (F.mul g.1 (F.log g.1)))
                (F.mul g.1 (F.mul h (F.log h)))) := by
      apply efSum_map_congr
      intro h hh
      have hpos_h : F.Pos h := hpos_inner g hg h hh
      simp only [Function.comp_apply]
      rw [F.log_mul g.1 h hp hpos_h, F.mul_add]
      congr 1
      · rw [F.mul_comm g.1 h, F.mul_assoc]
      · rw [F.mul_assoc]
    rw [hcongr, efSum_map_add]
    congr 1
    · rw [efSum_mul_right, hnorm_inner g hg, F.one_mul]
    · change efSum F (g.2.map (F.mul g.1 ∘ fun h => F.mul h (F.log h))) = _
      rw [← List.map_map, efSum_mul_left]
  rw [efSum_map_congr F groups _ _ hgroup, efSum_map_add, F.neg_add]
  congr 1
  · rw [List.map_map]; rfl
  · rw [← efSum_neg, List.map_map]
    apply efSum_map_congr
    intro g _
    simp only [Function.comp_apply, F.mul_neg]

/-- Shannon entropy of a uniform distribution on `m > 0` microstates equals `log m`. -/
theorem uniform_shannon_entropy (F : EntropyField) {m : Nat} (hm : 0 < m) :
    shannonEntropy F (List.replicate m (F.inv (F.ofNat m))) = F.log (F.ofNat m) := by
  have hpos_m : F.Pos (F.ofNat m) := F.pos_ofNat hm
  unfold shannonEntropy
  rw [List.map_replicate, efSum_replicate, F.log_inv hpos_m, F.mul_neg, F.mul_neg,
      ← F.mul_assoc, F.mul_inv_cancel _ hpos_m, F.one_mul, F.neg_neg]

/-- Bosonic prime-power specialization (`n = 2^k`): singleton inner fibers contribute `0`,
    leaving pure Catalan bosonic entropy `S_ent(2^k) = S_bos(k)`. -/
theorem bosonic_entanglement_specialization (F : EntropyField) (ps : List F.R)
    (hpos : ∀ p ∈ ps, F.Pos p) :
    shannonEntropy F ((ps.map fun p => (p, [F.one])).flatMap fun g => g.2.map (F.mul g.1)) =
    shannonEntropy F ps := by
  have hchain := entanglement_chain_rule F (ps.map fun p => (p, [F.one]))
    (by intro g hg; simp only [List.mem_map] at hg; rcases hg with ⟨p, hp, rfl⟩; exact hpos p hp)
    (by intro g hg h hh; simp only [List.mem_map] at hg; rcases hg with ⟨p, _, rfl⟩
        simp only [List.mem_singleton] at hh; subst hh; exact F.pos_one)
    (by intro g hg; simp only [List.mem_map] at hg; rcases hg with ⟨p, _, rfl⟩
        simp [efSum, F.add_zero])
  rw [hchain]
  have hfst : (ps.map fun p => (p, [F.one])).map Prod.fst = ps := by
    have haux : ∀ xs : List F.R, (xs.map fun p => (p, [F.one])).map Prod.fst = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ tl iht => simp only [List.map_cons, iht]
    exact haux ps
  have hzero : efSum F ((ps.map fun p => (p, [F.one])).map fun g => F.mul g.1 (shannonEntropy F g.2)) = F.zero := by
    rw [List.map_map]
    have hcongr :
        efSum F (ps.map ((fun g : F.R × List F.R => F.mul g.1 (shannonEntropy F g.2)) ∘ fun p => (p, [F.one]))) =
        efSum F (ps.map fun _ => F.zero) := by
      apply efSum_map_congr
      intro p _
      simp only [Function.comp_apply, shannonEntropy, List.map_cons, List.map_nil, efSum,
                 F.log_one, F.mul_zero, F.add_zero, F.neg_zero]
    rw [hcongr]
    have hz : ∀ xs : List F.R, efSum F (xs.map fun _ => F.zero) = F.zero := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ tl iht => simp [efSum, F.zero_add, iht]
    exact hz ps
  rw [hfst, hzero, F.add_zero]

/-- Catalan bosonic root-cut probability `p_j^{bos}(k) = C_{j-1} C_{k-j-1} / C_{k-1}`
    for `1 ≤ j ≤ k - 1`. -/
def catProb (F : EntropyField) (k j : Nat) : F.R :=
  F.div (F.mul (F.ofNat (catalan (j - 1))) (F.ofNat (catalan (k - j - 1))))
        (F.ofNat (catalan (k - 1)))

theorem catProb_pos (F : EntropyField) (k j : Nat) : F.Pos (catProb F k j) :=
  F.pos_div (F.pos_mul _ _ (F.pos_ofNat (catalan_pos _)) (F.pos_ofNat (catalan_pos _)))
            (F.pos_ofNat (catalan_pos _))

/-- Normalization of the Catalan root-cut distribution: `∑_{j=1}^{k-1} p_j^{bos}(k) = 1`
    for every `k ≥ 2` (immediate from the Segner convolution recurrence). -/
theorem catProb_sum_eq_one (F : EntropyField) (k : Nat) (hk : 2 ≤ k) :
    efSum F ((List.finRange (k - 1)).map fun i => catProb F k (i.val + 1)) = F.one := by
  have hk2 : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rcases hk2 with ⟨m, rfl⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  have hpull :
      efSum F ((List.finRange (m + 1)).map fun i => catProb F (m + 2) (i.val + 1)) =
      F.div (efSum F ((List.finRange (m + 1)).map fun i =>
               F.ofNat (catalan i.val * catalan (m - i.val))))
            (F.ofNat (catalan (m + 1))) := by
    unfold EntropyField.div
    rw [← efSum_mul_right]
    rw [List.map_map]
    apply efSum_map_congr
    intro i _
    simp only [Function.comp_apply, catProb, EntropyField.div]
    have h1 : i.val + 1 - 1 = i.val := by omega
    have h2 : m + 2 - (i.val + 1) - 1 = m - i.val := by omega
    have h3 : m + 2 - 1 = m + 1 := by omega
    rw [h1, h2, h3, F.ofNat_mul]
  rw [hpull, efSum_ofNat_map, ← catalan_succ m, F.div_self (F.pos_ofNat (catalan_pos _))]

/-- **Algebraic Squarefree Specialization (`squarefree_entanglement_specialization`):**
    For squarefree integers `n = p₁⋯p_k` (`k ≥ 2`), where each degree-`j` root-cut
    fiber consists of `C(k, j)` equiprobable divisors of weight `p_j / C(k, j)`:
      `S_sf(k) = S_bos(k) + ∑_{j=1}^{k-1} p_j^{bos}(k) * log(C(k, j))`. -/
theorem squarefree_entanglement_specialization (F : EntropyField) (k : Nat) (_hk : 2 ≤ k) :
    let sfGroups : List (F.R × List F.R) :=
      (List.finRange (k - 1)).map fun i =>
        let j := i.val + 1
        (catProb F k j, List.replicate (choose k j) (F.inv (F.ofNat (choose k j))))
    shannonEntropy F (sfGroups.flatMap fun g => g.2.map (F.mul g.1)) =
    F.add
      (shannonEntropy F ((List.finRange (k - 1)).map fun i => catProb F k (i.val + 1)))
      (efSum F ((List.finRange (k - 1)).map fun i =>
        F.mul (catProb F k (i.val + 1)) (F.log (F.ofNat (choose k (i.val + 1)))))) := by
  intro sfGroups
  have hchain := entanglement_chain_rule F sfGroups
    (by
      intro g hg
      simp only [sfGroups, List.mem_map] at hg
      rcases hg with ⟨i, _, rfl⟩
      exact catProb_pos F k (i.val + 1))
    (by
      intro g hg h hh
      simp only [sfGroups, List.mem_map] at hg
      rcases hg with ⟨i, _, rfl⟩
      simp only [List.mem_replicate] at hh
      rcases hh with ⟨_, rfl⟩
      have hi : i.val + 1 ≤ k := by omega
      exact F.pos_inv _ (F.pos_ofNat (choose_pos hi)))
    (by
      intro g hg
      simp only [sfGroups, List.mem_map] at hg
      rcases hg with ⟨i, _, rfl⟩
      have hi : i.val + 1 ≤ k := by omega
      rw [efSum_replicate, F.mul_inv_cancel _ (F.pos_ofNat (choose_pos hi))])
  rw [hchain]
  congr 1
  · simp only [sfGroups, List.map_map]; rfl
  · simp only [sfGroups, List.map_map]
    apply efSum_map_congr
    intro i _
    have hi : i.val + 1 ≤ k := by omega
    simp only [Function.comp_apply]
    rw [uniform_shannon_entropy F (choose_pos hi)]

/-! ## Section 4: Exact Finite-M Catalan–Stirling Telescoping Identities -/

/-- **Exact Integer Telescoping Identity (`q_j = a_j - a_{j+1}` scaled by `4^{j+1}`):**
    For every `m ≥ 0` (setting `j = m + 1`):
      `4 * C_m + 2 * (m + 2) * C_{m+1} = 8 * (m + 1) * C_m`,
    i.e., `4 * C_{j-1} = 8 * j * C_{j-1} - 2 * (j + 1) * C_j`. -/
theorem catalan_telescoping_nat (m : Nat) :
    4 * catalan m + 2 * (m + 2) * catalan (m + 1) = 8 * (m + 1) * catalan m := by
  have h := catalan_ratio_recurrence m
  calc 4 * catalan m + 2 * (m + 2) * catalan (m + 1)
      = 4 * catalan m + 2 * ((m + 2) * catalan (m + 1)) := by grind
    _ = 4 * catalan m + 2 * (2 * (2 * m + 1) * catalan m) := by rw [h]
    _ = 8 * (m + 1) * catalan m := by grind

/-- Integer step identity `(2m + 1) a_{m+1} = 2(m + 1) a_{m+2}` scaled by `4^{m+2}`. -/
theorem catalan_a_step_nat (m : Nat) :
    8 * (2 * m + 1) * (m + 1) * catalan m = 4 * (m + 1) * (m + 2) * catalan (m + 1) := by
  have h := catalan_ratio_recurrence m
  calc 8 * (2 * m + 1) * (m + 1) * catalan m
      = 4 * (m + 1) * (2 * (2 * m + 1) * catalan m) := by grind
    _ = 4 * (m + 1) * ((m + 2) * catalan (m + 1)) := by rw [← h]
    _ = 4 * (m + 1) * (m + 2) * catalan (m + 1) := by grind

/-- **Exact Integer Finite-M Catalan Sum (`∑_{j=1}^M a_j = 2 M a_{M+1}` scaled by `4^{M+1}`):**
    `∑_{j=1}^{M} 2 j C_{j-1} 4^{M + 1 - j} = 4 M (M + 1) C_M`. -/
theorem catalan_a_sum_nat (M : Nat) :
    listSum ((List.finRange M).map fun i => 2 * (i.val + 1) * catalan i.val * 4 ^ (M - i.val)) =
    4 * M * (M + 1) * catalan M := by
  induction M with
  | zero => simp [List.finRange, listSum]
  | succ m ih =>
    rw [listSum_finRange_succ_last (fun i => 2 * (i + 1) * catalan i * 4 ^ (m + 1 - i)) m]
    have hpow :
        listSum ((List.finRange m).map fun i => 2 * (i.val + 1) * catalan i.val * 4 ^ (m + 1 - i.val)) =
        4 * listSum ((List.finRange m).map fun i => 2 * (i.val + 1) * catalan i.val * 4 ^ (m - i.val)) := by
      rw [← listSum_mul_left, List.map_map]
      apply listSum_map_congr
      intro i _
      have hi : i.val < m := i.isLt
      have hsub : m + 1 - i.val = (m - i.val) + 1 := by omega
      simp only [Function.comp_apply]
      rw [hsub, Nat.pow_succ]
      grind
    rw [hpow, ih]
    have hlast : m + 1 - m = 1 := by omega
    rw [hlast, Nat.pow_one]
    have hstep := catalan_a_step_nat m
    grind

/-- Catalan tail weight `q_j = C_{j-1} / 4^j` (`j ≥ 1`) in an `EntropyField`. -/
def catQ (F : EntropyField) (j : Nat) : F.R :=
  F.div (F.ofNat (catalan (j - 1))) (F.ofNat (4 ^ j))

/-- Catalan telescoping potential `a_j = 2 j q_j = 2 j C_{j-1} / 4^j` (`j ≥ 1`). -/
def catA (F : EntropyField) (j : Nat) : F.R :=
  F.div (F.ofNat (2 * j * catalan (j - 1))) (F.ofNat (4 ^ j))

theorem pow4_pos (n : Nat) : 0 < 4 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [Nat.pow_succ]; omega

theorem catA_eq_two_mul_catQ (F : EntropyField) (j : Nat) :
    catA F j = F.mul (F.ofNat (2 * j)) (catQ F j) := by
  unfold catA catQ EntropyField.div
  rw [F.ofNat_mul, F.mul_assoc]

theorem catA_one (F : EntropyField) : catA F 1 = F.inv (F.ofNat 2) := by
  unfold catA
  have h1 : 2 * 1 * catalan (1 - 1) = 2 := by simp [catalan_zero]
  have h2 : 4 ^ 1 = 4 := rfl
  rw [h1, h2]
  have hpos4 : F.Pos (F.ofNat 4) := F.pos_ofNat (by omega)
  have hpos2 : F.Pos (F.ofNat 2) := F.pos_ofNat (by omega)
  have hdiv : F.inv (F.ofNat 2) = F.div F.one (F.ofNat 2) := by
    unfold EntropyField.div; rw [F.one_mul]
  rw [hdiv]
  apply F.div_eq_div_of_mul_eq hpos4 hpos2
  rw [← F.ofNat_mul, F.one_mul]

/-- **Exact Telescoping Identity in `EntropyField`:** `q_j = a_j - a_{j+1}` for all `j ≥ 1`. -/
theorem catalan_q_eq_a_sub_a (F : EntropyField) (j : Nat) (hj : 1 ≤ j) :
    catQ F j = F.sub (catA F j) (catA F (j + 1)) := by
  have hm : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rcases hm with ⟨m, rfl⟩
  -- Prove q_{m+1} + a_{m+2} = a_{m+1}
  have hadd : F.add (catQ F (m + 1)) (catA F (m + 2)) = catA F (m + 1) := by
    have hpos1 : F.Pos (F.ofNat (4 ^ (m + 1))) := F.pos_ofNat (pow4_pos _)
    have hpos2 : F.Pos (F.ofNat (4 ^ (m + 2))) := F.pos_ofNat (pow4_pos _)
    have hq_scale :
        catQ F (m + 1) = F.div (F.ofNat (4 * catalan m)) (F.ofNat (4 ^ (m + 2))) := by
      unfold catQ
      apply F.div_eq_div_of_mul_eq hpos1 hpos2
      rw [← F.ofNat_mul, ← F.ofNat_mul]
      congr 1
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, Nat.pow_succ]
      grind
    have ha_scale :
        catA F (m + 1) = F.div (F.ofNat (8 * (m + 1) * catalan m)) (F.ofNat (4 ^ (m + 2))) := by
      unfold catA
      apply F.div_eq_div_of_mul_eq hpos1 hpos2
      rw [← F.ofNat_mul, ← F.ofNat_mul]
      congr 1
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, Nat.pow_succ]
      grind
    rw [hq_scale, ha_scale]
    unfold catA
    have hsub2 : m + 2 - 1 = m + 1 := by omega
    rw [hsub2, F.div_add_div_same, ← F.ofNat_add, catalan_telescoping_nat m]
  rw [← hadd, F.add_sub_cancel]

/-- **Exact Finite-M Catalan Tail Telescoping:** `∑_{j=1}^M q_j = a_1 - a_{M+1}`. -/
theorem catalan_q_sum_telescope (F : EntropyField) (M : Nat) :
    efSumRange F (fun i => catQ F (i + 1)) M = F.sub (catA F 1) (catA F (M + 1)) := by
  induction M with
  | zero => simp [efSumRange, F.sub_self]
  | succ m ih =>
    simp only [efSumRange]
    rw [ih, catalan_q_eq_a_sub_a F (m + 1) (by omega)]
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg]
    calc F.add (F.add (catA F 1) (F.neg (catA F (m + 1))))
               (F.add (catA F (m + 1)) (F.neg (catA F (m + 2))))
        = F.add (catA F 1) (F.add (F.add (F.neg (catA F (m + 1))) (catA F (m + 1)))
                                  (F.neg (catA F (m + 2)))) := by
          rw [F.add_assoc, ← F.add_assoc (F.neg (catA F (m + 1)))]
      _ = F.add (catA F 1) (F.neg (catA F (m + 2))) := by
          rw [F.neg_add_cancel, F.zero_add]

/-- **Exact Finite-M Potential Sum:** `∑_{j=1}^M a_j = 2 M a_{M+1}` over ANY `EntropyField`. -/
theorem catalan_a_sum_eq_two_mul (F : EntropyField) (M : Nat) :
    efSumRange F (fun i => catA F (i + 1)) M =
    F.mul (F.ofNat (2 * M)) (catA F (M + 1)) := by
  induction M with
  | zero => simp [efSumRange, EntropyField.ofNat, F.zero_mul]
  | succ m ih =>
    simp only [efSumRange]
    rw [ih]
    -- Show (2*m + 1) * a_{m+1} = 2*(m + 1) * a_{m+2}
    have hstep :
        F.mul (F.ofNat (2 * m + 1)) (catA F (m + 1)) =
        F.mul (F.ofNat (2 * (m + 1))) (catA F (m + 2)) := by
      unfold catA EntropyField.div
      rw [← F.mul_assoc, ← F.mul_assoc, ← F.ofNat_mul, ← F.ofNat_mul]
      change F.div (F.ofNat ((2 * m + 1) * (2 * (m + 1) * catalan (m + 1 - 1)))) (F.ofNat (4 ^ (m + 1))) =
             F.div (F.ofNat ((2 * (m + 1)) * (2 * (m + 2) * catalan (m + 2 - 1)))) (F.ofNat (4 ^ (m + 2)))
      apply F.div_eq_div_of_mul_eq (F.pos_ofNat (pow4_pos _)) (F.pos_ofNat (pow4_pos _))
      rw [← F.ofNat_mul, ← F.ofNat_mul]
      congr 1
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2, Nat.pow_succ (4) (m + 1)]
      have hnat := catalan_a_step_nat m
      grind
    calc F.add (F.mul (F.ofNat (2 * m)) (catA F (m + 1))) (catA F (m + 1))
        = F.mul (F.add (F.ofNat (2 * m)) F.one) (catA F (m + 1)) := by
          rw [F.add_mul, F.one_mul]
      _ = F.mul (F.ofNat (2 * m + 1)) (catA F (m + 1)) := rfl
      _ = F.mul (F.ofNat (2 * (m + 1))) (catA F (m + 2)) := hstep

/-- Exact linear-moment Catalan identity: `∑_{j=1}^M j q_j = M a_{M+1}`. -/
theorem catalan_jq_sum_eq (F : EntropyField) (M : Nat) :
    efSumRange F (fun i => F.mul (F.ofNat (i + 1)) (catQ F (i + 1))) M =
    F.mul (F.ofNat M) (catA F (M + 1)) := by
  have h2pos : F.Pos (F.ofNat 2) := F.pos_ofNat (by omega)
  apply F.mul_left_cancel_of_pos h2pos
  have hLHS :
      F.mul (F.ofNat 2) (efSumRange F (fun i => F.mul (F.ofNat (i + 1)) (catQ F (i + 1))) M) =
      efSumRange F (fun i => catA F (i + 1)) M := by
    rw [efSumRange_eq_efSum_finRange, efSumRange_eq_efSum_finRange, ← efSum_mul_left, List.map_map]
    apply efSum_map_congr
    intro i _
    simp only [Function.comp_apply]
    rw [catA_eq_two_mul_catQ, F.ofNat_mul, F.mul_assoc]
  rw [hLHS, catalan_a_sum_eq_two_mul, F.ofNat_mul, F.mul_assoc]

/-- **Lemma 2.3 (`catalan_stirling_telescoping` — Exact Finite-M Summation-by-Parts Lemma):**
    For EVERY observable `f : Nat → F.R` and EVERY cutoff `M ≥ 0` over ANY `EntropyField`:
      `∑_{j=1}^{M} q_j f(j) = a_1 f(1) - a_{M+1} f(M+1) + ∑_{j=1}^{M} a_{j+1} (f(j+1) - f(j))`. -/
theorem catalan_stirling_telescoping (F : EntropyField) (f : Nat → F.R) (M : Nat) :
    efSumRange F (fun i => F.mul (catQ F (i + 1)) (f (i + 1))) M =
    F.add
      (F.sub (F.mul (catA F 1) (f 1)) (F.mul (catA F (M + 1)) (f (M + 1))))
      (efSumRange F (fun i => F.mul (catA F (i + 2)) (F.sub (f (i + 2)) (f (i + 1)))) M) := by
  induction M with
  | zero =>
    simp only [efSumRange, F.sub_self, F.add_zero]
  | succ m ih =>
    simp only [efSumRange]
    rw [ih, catalan_q_eq_a_sub_a F (m + 1) (by omega), F.sub_mul, F.mul_sub]
    -- Pure abelian-group cancellation:
    -- ((A1 - Am1) + S) + (Am1 - Am2_f1) = (A1 - Am2_f2) + (S + (Am2_f2 - Am2_f1))
    let A1 := F.mul (catA F 1) (f 1)
    let Am1 := F.mul (catA F (m + 1)) (f (m + 1))
    let Am2_f1 := F.mul (catA F (m + 2)) (f (m + 1))
    let Am2_f2 := F.mul (catA F (m + 2)) (f (m + 2))
    let S := efSumRange F (fun i => F.mul (catA F (i + 2)) (F.sub (f (i + 2)) (f (i + 1)))) m
    change F.add (F.add (F.sub A1 Am1) S) (F.sub Am1 Am2_f1) =
           F.add (F.sub A1 Am2_f2) (F.add S (F.sub Am2_f2 Am2_f1))
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg]
    calc F.add (F.add (F.add A1 (F.neg Am1)) S) (F.add Am1 (F.neg Am2_f1))
        = F.add S (F.add (F.add A1 (F.neg Am1)) (F.add Am1 (F.neg Am2_f1))) := by
          rw [F.add_comm (F.add A1 (F.neg Am1)) S, F.add_assoc]
      _ = F.add S (F.add A1 (F.add (F.add (F.neg Am1) Am1) (F.neg Am2_f1))) := by
          congr 1
          rw [F.add_assoc A1 (F.neg Am1), ← F.add_assoc (F.neg Am1) Am1]
      _ = F.add S (F.add A1 (F.neg Am2_f1)) := by
          rw [F.neg_add_cancel, F.zero_add]
      _ = F.add S (F.add A1 (F.add (F.add (F.neg Am2_f2) Am2_f2) (F.neg Am2_f1))) := by
          rw [F.neg_add_cancel, F.zero_add]
      _ = F.add S (F.add (F.add A1 (F.neg Am2_f2)) (F.add Am2_f2 (F.neg Am2_f1))) := by
          congr 1
          rw [F.add_assoc (F.neg Am2_f2) Am2_f2, ← F.add_assoc A1 (F.neg Am2_f2)]
      _ = F.add (F.add A1 (F.neg Am2_f2)) (F.add S (F.add Am2_f2 (F.neg Am2_f1))) := by
          rw [← F.add_assoc, F.add_comm S (F.add A1 (F.neg Am2_f2)), F.add_assoc]

/-- Interior-boundary form of `catalan_stirling_telescoping` for `M ≥ 1`:
    `∑_{j=1}^{M} q_j f(j) = a_1 f(1) - a_{M+1} f(M) + ∑_{j=1}^{M-1} a_{j+1} (f(j+1) - f(j))`. -/
theorem catalan_stirling_telescoping_interior (F : EntropyField) (f : Nat → F.R) (M : Nat)
    (hM : 1 ≤ M) :
    efSumRange F (fun i => F.mul (catQ F (i + 1)) (f (i + 1))) M =
    F.add
      (F.sub (F.mul (catA F 1) (f 1)) (F.mul (catA F (M + 1)) (f M)))
      (efSumRange F (fun i => F.mul (catA F (i + 2)) (F.sub (f (i + 2)) (f (i + 1)))) (M - 1)) := by
  have hm : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rcases hm with ⟨m, rfl⟩
  rw [catalan_stirling_telescoping F f (m + 1)]
  simp only [efSumRange, Nat.add_sub_cancel]
  rw [F.mul_sub]
  let A1 := F.mul (catA F 1) (f 1)
  let Am1 := F.mul (catA F (m + 2)) (f (m + 1))
  let Am2 := F.mul (catA F (m + 2)) (f (m + 2))
  let S := efSumRange F (fun i => F.mul (catA F (i + 2)) (F.sub (f (i + 2)) (f (i + 1)))) m
  change F.add (F.sub A1 Am2) (F.add S (F.sub Am2 Am1)) =
         F.add (F.sub A1 Am1) S
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg]
  calc F.add (F.add A1 (F.neg Am2)) (F.add S (F.add Am2 (F.neg Am1)))
      = F.add S (F.add (F.add A1 (F.neg Am2)) (F.add Am2 (F.neg Am1))) := by
        rw [F.add_comm S (F.add Am2 (F.neg Am1)), ← F.add_assoc,
            F.add_comm (F.add (F.add A1 (F.neg Am2)) (F.add Am2 (F.neg Am1))) S]
    _ = F.add S (F.add A1 (F.add (F.add (F.neg Am2) Am2) (F.neg Am1))) := by
        congr 1
        rw [F.add_assoc A1 (F.neg Am2), ← F.add_assoc (F.neg Am2) Am2]
    _ = F.add (F.add A1 (F.neg Am1)) S := by
        rw [F.neg_add_cancel, F.zero_add, F.add_comm]

/-- **Algebraic Linear-Drift Identity (`catalan_stirling_drift_decomposition`):**
    For any linear-plus-remainder decomposition `f(j) = j * L + r(j)`,
      `∑_{j=1}^{M} q_j f(j) = M a_{M+1} L + ∑_{j=1}^{M} q_j r(j)`. -/
theorem catalan_stirling_drift_decomposition (F : EntropyField) (L : F.R) (r : Nat → F.R) (M : Nat) :
    efSumRange F (fun i => F.mul (catQ F (i + 1)) (F.add (F.mul (F.ofNat (i + 1)) L) (r (i + 1)))) M =
    F.add
      (F.mul (F.mul (F.ofNat M) (catA F (M + 1))) L)
      (efSumRange F (fun i => F.mul (catQ F (i + 1)) (r (i + 1))) M) := by
  have hsplit :
      efSumRange F (fun i => F.mul (catQ F (i + 1)) (F.add (F.mul (F.ofNat (i + 1)) L) (r (i + 1)))) M =
      efSumRange F (fun i => F.add
        (F.mul (F.mul (F.ofNat (i + 1)) (catQ F (i + 1))) L)
        (F.mul (catQ F (i + 1)) (r (i + 1)))) M := by
    apply efSumRange_congr
    intro i _
    rw [F.mul_add]
    congr 1
    rw [← F.mul_assoc, F.mul_comm (catQ F (i + 1)) (F.ofNat (i + 1))]
  rw [hsplit, efSumRange_add, efSumRange_mul_right, catalan_jq_sum_eq]

/-- **Lemma 2.3 (`catalan_log_factorial_telescoping` — Exact Finite-M Log-Factorial Identity):**
    For EVERY cutoff `M ≥ 1` over ANY `EntropyField`:
      `∑_{j=1}^{M} q_j (log(j!) - 2 j log j + 2 j) = a_{M+1} (2 M - log(M!))`.
    Directly specializes `catalan_stirling_telescoping_interior` to `f(j) = log(j!)` and combines
    with `catalan_jq_sum_eq`! -/
theorem catalan_log_factorial_telescoping (F : EntropyField) (M : Nat) (hM : 1 ≤ M) :
    efSumRange F (fun i =>
      F.mul (catQ F (i + 1))
        (F.add (F.sub (F.log (F.ofNat (factorial (i + 1))))
                      (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1)))))
               (F.ofNat (2 * (i + 1))))) M =
    F.mul (catA F (M + 1))
      (F.sub (F.ofNat (2 * M)) (F.log (F.ofNat (factorial M)))) := by
  let f : Nat → F.R := fun j => F.log (F.ofNat (factorial j))
  have hf1 : f 1 = F.zero := by
    simp only [f, factorial, Nat.mul_one, F.ofNat_one, F.log_one]
  have hf_diff : ∀ i, F.sub (f (i + 2)) (f (i + 1)) = F.log (F.ofNat (i + 2)) := by
    intro i
    change F.sub (F.log (F.ofNat (factorial (i + 2)))) (F.log (F.ofNat (factorial (i + 1)))) =
           F.log (F.ofNat (i + 2))
    rw [factorial_succ (i + 1), F.ofNat_mul,
        F.log_mul _ _ (F.pos_ofNat (Nat.succ_pos _)) (F.pos_ofNat (factorial_pos _)),
        F.add_sub_cancel]
  have htel := catalan_stirling_telescoping_interior F f M hM
  rw [hf1, F.mul_zero] at htel
  have hzero_sub : ∀ x, F.sub F.zero x = F.neg x := fun x => by
    rw [F.sub_eq_add_neg, F.zero_add]
  rw [hzero_sub] at htel
  have hsum_log :
      efSumRange F (fun i => F.mul (catA F (i + 2)) (F.sub (f (i + 2)) (f (i + 1)))) (M - 1) =
      efSumRange F (fun i => F.mul (catQ F (i + 1))
        (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1))))) M := by
    have hm : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    rcases hm with ⟨m, rfl⟩
    simp only [Nat.add_sub_cancel]
    have hshift :
        ∀ n,
          efSumRange F (fun i => F.mul (catQ F (i + 1))
            (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1))))) (n + 1) =
          efSumRange F (fun i => F.mul (catA F (i + 2)) (F.sub (f (i + 2)) (f (i + 1)))) n := by
      intro n
      induction n with
      | zero =>
        simp only [efSumRange, F.zero_add, F.ofNat_one, F.log_one, F.mul_zero]
      | succ k ih =>
        change F.add
          (efSumRange F (fun i => F.mul (catQ F (i + 1))
            (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1))))) (k + 1))
          (F.mul (catQ F (k + 2))
            (F.mul (F.ofNat (2 * (k + 2))) (F.log (F.ofNat (k + 2))))) =
          F.add
            (efSumRange F (fun i => F.mul (catA F (i + 2)) (F.sub (f (i + 2)) (f (i + 1)))) k)
            (F.mul (catA F (k + 2)) (F.sub (f (k + 2)) (f (k + 1))))
        rw [ih, hf_diff k]
        congr 1
        rw [catA_eq_two_mul_catQ F (k + 2), F.mul_comm (catQ F (k + 2)), F.mul_assoc,
            F.mul_comm (F.log (F.ofNat (k + 2))) (catQ F (k + 2)), ← F.mul_assoc]
    exact (hshift m).symm
  rw [hsum_log] at htel
  have hsum_2j :
      efSumRange F (fun i => F.mul (catQ F (i + 1)) (F.ofNat (2 * (i + 1)))) M =
      F.mul (catA F (M + 1)) (F.ofNat (2 * M)) := by
    have hstep :
        efSumRange F (fun i => F.mul (catQ F (i + 1)) (F.ofNat (2 * (i + 1)))) M =
        efSumRange F (fun i => catA F (i + 1)) M := by
      apply efSumRange_congr
      intro i _
      rw [catA_eq_two_mul_catQ F (i + 1), F.mul_comm]
    rw [hstep, catalan_a_sum_eq_two_mul, F.ofNat_mul, F.mul_comm (catA F (M + 1)), F.mul_assoc]
  have hLHS :
      efSumRange F (fun i =>
        F.mul (catQ F (i + 1))
          (F.add (F.sub (F.log (F.ofNat (factorial (i + 1))))
                        (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1)))))
                 (F.ofNat (2 * (i + 1))))) M =
      F.add
        (F.add
          (efSumRange F (fun i => F.mul (catQ F (i + 1)) (f (i + 1))) M)
          (F.neg (efSumRange F (fun i => F.mul (catQ F (i + 1))
            (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1))))) M)))
        (efSumRange F (fun i => F.mul (catQ F (i + 1)) (F.ofNat (2 * (i + 1)))) M) := by
    have hsplit1 :
        efSumRange F (fun i =>
          F.mul (catQ F (i + 1))
            (F.add (F.sub (f (i + 1))
                          (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1)))))
                   (F.ofNat (2 * (i + 1))))) M =
        F.add
          (efSumRange F (fun i => F.add
            (F.mul (catQ F (i + 1)) (f (i + 1)))
            (F.neg (F.mul (catQ F (i + 1))
              (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1))))))) M)
          (efSumRange F (fun i => F.mul (catQ F (i + 1)) (F.ofNat (2 * (i + 1)))) M) := by
      rw [← efSumRange_add]
      apply efSumRange_congr
      intro i _
      rw [F.mul_add, F.mul_sub, F.sub_eq_add_neg]
    rw [hsplit1, efSumRange_add]
    congr 2
    have hneg_sum : ∀ n,
        efSumRange F (fun i => F.neg (F.mul (catQ F (i + 1))
          (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1)))))) n =
        F.neg (efSumRange F (fun i => F.mul (catQ F (i + 1))
          (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1))))) n) := by
      intro n
      induction n with
      | zero => simp [efSumRange, F.neg_zero]
      | succ k ih => simp [efSumRange, ih, F.neg_add]
    exact hneg_sum M
  rw [hLHS, htel, hsum_2j]
  let A := F.mul (catA F (M + 1)) (f M)
  let S := efSumRange F (fun i => F.mul (catQ F (i + 1))
    (F.mul (F.ofNat (2 * (i + 1))) (F.log (F.ofNat (i + 1))))) M
  let T := F.mul (catA F (M + 1)) (F.ofNat (2 * M))
  change F.add (F.add (F.add (F.neg A) S) (F.neg S)) T =
         F.mul (catA F (M + 1)) (F.sub (F.ofNat (2 * M)) (f M))
  rw [F.add_assoc (F.neg A) S (F.neg S), F.add_neg_cancel, F.add_zero,
      F.add_comm (F.neg A) T, ← F.sub_eq_add_neg, F.mul_sub]

end PrimeLeaf2
