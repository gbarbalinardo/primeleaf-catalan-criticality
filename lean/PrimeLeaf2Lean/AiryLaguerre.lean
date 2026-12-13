namespace PrimeLeaf2

/-!
# AiryLaguerre: Laguerre Turning-Point ODE, Exact Scaled Airy Deformation,
and Exact Loop–Redshift Airy Riccati Unification

Finite differential-ring polynomial identities supporting Section 5
(`thm:redshift_airy`, `thm:loop_airy`, `thm:unification_stokes`) of Paper 2
(*Catalan Criticality in the Prime-Leaf Tree Gas*), extending Paper 1's
commutative `DiffRing` framework (`Bridge3_Loops.lean`).
Analytic convergence, solution selection, and Taylor remainder bounds are
proved on paper.
-/

/-! ## Section 1: Commutative Differential Rings (`DiffRing`) -/

/-- A commutative ring equipped with a derivation `D` obeying additivity and Leibniz rule
    (matching Paper 1's `Bridge3_Loops.lean` specification). -/
structure DiffRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  neg : R → R
  mul : R → R → R
  D : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  D_add : ∀ a b, D (add a b) = add (D a) (D b)
  D_mul : ∀ a b, D (mul a b) = add (mul (D a) b) (mul a (D b))
  D_neg : ∀ a, D (neg a) = neg (D a)

namespace DiffRing

/-- Natural-number scalar embedding `n ↦ n · 1` in any `DiffRing`. -/
def ofNat (DR : DiffRing) : Nat → DR.R
  | 0 => DR.zero
  | n + 1 => DR.add (DR.ofNat n) DR.one

theorem zero_add (DR : DiffRing) (a : DR.R) : DR.add DR.zero a = a := by
  rw [DR.add_comm, DR.add_zero]

theorem neg_add_cancel (DR : DiffRing) (a : DR.R) : DR.add (DR.neg a) a = DR.zero := by
  rw [DR.add_comm, DR.add_neg_cancel]

theorem add_left_comm (DR : DiffRing) (a b c : DR.R) :
    DR.add a (DR.add b c) = DR.add b (DR.add a c) := by
  rw [← DR.add_assoc, DR.add_comm a b, DR.add_assoc]

theorem mul_one (DR : DiffRing) (a : DR.R) : DR.mul a DR.one = a := by
  rw [DR.mul_comm, DR.one_mul]

theorem mul_zero (DR : DiffRing) (a : DR.R) : DR.mul a DR.zero = DR.zero := by
  rw [DR.mul_comm, DR.zero_mul]

theorem add_mul (DR : DiffRing) (a b c : DR.R) :
    DR.mul (DR.add a b) c = DR.add (DR.mul a c) (DR.mul b c) := by
  rw [DR.mul_comm, DR.mul_add, DR.mul_comm c a, DR.mul_comm c b]

theorem mul_left_comm (DR : DiffRing) (a b c : DR.R) :
    DR.mul a (DR.mul b c) = DR.mul b (DR.mul a c) := by
  rw [← DR.mul_assoc, DR.mul_comm a b, DR.mul_assoc]

theorem eq_neg_of_add_eq_zero (DR : DiffRing) {a b : DR.R} (h : DR.add a b = DR.zero) :
    b = DR.neg a := by
  calc b = DR.add DR.zero b := (DR.zero_add b).symm
    _ = DR.add (DR.add (DR.neg a) a) b := by rw [DR.neg_add_cancel]
    _ = DR.add (DR.neg a) (DR.add a b) := DR.add_assoc _ _ _
    _ = DR.add (DR.neg a) DR.zero := by rw [h]
    _ = DR.neg a := DR.add_zero _

theorem neg_zero (DR : DiffRing) : DR.neg DR.zero = DR.zero :=
  (DR.eq_neg_of_add_eq_zero (DR.add_zero DR.zero)).symm

theorem neg_neg (DR : DiffRing) (a : DR.R) : DR.neg (DR.neg a) = a :=
  (DR.eq_neg_of_add_eq_zero (DR.neg_add_cancel a)).symm

theorem neg_add (DR : DiffRing) (a b : DR.R) :
    DR.neg (DR.add a b) = DR.add (DR.neg a) (DR.neg b) := by
  symm
  apply DR.eq_neg_of_add_eq_zero
  calc DR.add (DR.add a b) (DR.add (DR.neg a) (DR.neg b))
      = DR.add (DR.add a (DR.neg a)) (DR.add b (DR.neg b)) := by
        rw [DR.add_assoc, ← DR.add_assoc b (DR.neg a), DR.add_comm b (DR.neg a),
            DR.add_assoc (DR.neg a), ← DR.add_assoc]
    _ = DR.zero := by rw [DR.add_neg_cancel, DR.add_neg_cancel, DR.add_zero]

theorem mul_neg (DR : DiffRing) (a b : DR.R) :
    DR.mul a (DR.neg b) = DR.neg (DR.mul a b) := by
  apply DR.eq_neg_of_add_eq_zero
  rw [← DR.mul_add, DR.add_neg_cancel, DR.mul_zero]

theorem neg_mul (DR : DiffRing) (a b : DR.R) :
    DR.mul (DR.neg a) b = DR.neg (DR.mul a b) := by
  rw [DR.mul_comm, DR.mul_neg, DR.mul_comm]

theorem mul_sub (DR : DiffRing) (a b c : DR.R) :
    DR.mul a (DR.sub b c) = DR.sub (DR.mul a b) (DR.mul a c) := by
  rw [DR.sub_eq_add_neg, DR.mul_add, DR.mul_neg, ← DR.sub_eq_add_neg]

theorem sub_mul (DR : DiffRing) (a b c : DR.R) :
    DR.mul (DR.sub a b) c = DR.sub (DR.mul a c) (DR.mul b c) := by
  rw [DR.sub_eq_add_neg, DR.add_mul, DR.neg_mul, ← DR.sub_eq_add_neg]

theorem sub_self (DR : DiffRing) (a : DR.R) : DR.sub a a = DR.zero := by
  rw [DR.sub_eq_add_neg, DR.add_neg_cancel]

theorem sub_eq_zero_iff (DR : DiffRing) (a b : DR.R) :
    DR.sub a b = DR.zero ↔ a = b := by
  constructor
  · intro h
    rw [DR.sub_eq_add_neg] at h
    calc a = DR.add a DR.zero := (DR.add_zero a).symm
      _ = DR.add a (DR.add (DR.neg b) b) := by rw [DR.neg_add_cancel]
      _ = DR.add (DR.add a (DR.neg b)) b := (DR.add_assoc _ _ _).symm
      _ = DR.add DR.zero b := by rw [h]
      _ = b := DR.zero_add b
  · intro h; subst h; exact DR.sub_self a

theorem neg_eq_zero_iff (DR : DiffRing) (a : DR.R) :
    DR.neg a = DR.zero ↔ a = DR.zero := by
  constructor
  · intro h
    calc a = DR.neg (DR.neg a) := (DR.neg_neg a).symm
      _ = DR.neg DR.zero := by rw [h]
      _ = DR.zero := DR.neg_zero
  · intro h; subst h; exact DR.neg_zero

theorem add_cancel_left (DR : DiffRing) (a b c : DR.R) (h : DR.add a b = DR.add a c) :
    b = c := by
  calc b = DR.add (DR.add (DR.neg a) a) b := by rw [DR.neg_add_cancel, DR.zero_add]
    _ = DR.add (DR.neg a) (DR.add a b) := DR.add_assoc _ _ _
    _ = DR.add (DR.neg a) (DR.add a c) := by rw [h]
    _ = DR.add (DR.add (DR.neg a) a) c := (DR.add_assoc _ _ _).symm
    _ = c := by rw [DR.neg_add_cancel, DR.zero_add]

theorem add_cancel_right (DR : DiffRing) (a b c : DR.R) (h : DR.add a c = DR.add b c) :
    a = b := by
  apply DR.add_cancel_left c
  rw [DR.add_comm c a, DR.add_comm c b, h]

theorem unit_left_cancel (DR : DiffRing) {u v x y : DR.R}
    (huv : DR.mul u v = DR.one) (h : DR.mul u x = DR.mul u y) : x = y := by
  calc x = DR.mul DR.one x := (DR.one_mul x).symm
    _ = DR.mul (DR.mul v u) x := by rw [DR.mul_comm v u, huv]
    _ = DR.mul v (DR.mul u x) := DR.mul_assoc _ _ _
    _ = DR.mul v (DR.mul u y) := by rw [h]
    _ = DR.mul (DR.mul v u) y := (DR.mul_assoc _ _ _).symm
    _ = DR.mul DR.one y := by rw [DR.mul_comm v u, huv]
    _ = y := DR.one_mul y

theorem unit_mul_eq_zero_iff (DR : DiffRing) {u v x : DR.R}
    (huv : DR.mul u v = DR.one) : DR.mul u x = DR.zero ↔ x = DR.zero := by
  constructor
  · intro h
    apply DR.unit_left_cancel huv
    rw [h, DR.mul_zero]
  · intro h; subst h; exact DR.mul_zero u

theorem ofNat_add (DR : DiffRing) (m n : Nat) :
    DR.ofNat (m + n) = DR.add (DR.ofNat m) (DR.ofNat n) := by
  induction n with
  | zero => simp [ofNat, DR.add_zero]
  | succ k ih => rw [← Nat.add_assoc, ofNat, ih, ofNat, DR.add_assoc]

theorem ofNat_mul (DR : DiffRing) (m n : Nat) :
    DR.ofNat (m * n) = DR.mul (DR.ofNat m) (DR.ofNat n) := by
  induction n with
  | zero => simp [ofNat, DR.mul_zero]
  | succ k ih => rw [Nat.mul_succ, DR.ofNat_add, ih, ofNat, DR.mul_add, DR.mul_one]

theorem ofNat_one (DR : DiffRing) : DR.ofNat 1 = DR.one := by
  simp [ofNat, DR.zero_add]

theorem ofNat_two (DR : DiffRing) : DR.ofNat 2 = DR.add DR.one DR.one := by
  simp [ofNat, DR.zero_add]

theorem two_mul (DR : DiffRing) (a : DR.R) : DR.mul (DR.ofNat 2) a = DR.add a a := by
  rw [DR.ofNat_two, DR.add_mul, DR.one_mul]

theorem four_eq_two_mul_two (DR : DiffRing) :
    DR.ofNat 4 = DR.mul (DR.ofNat 2) (DR.ofNat 2) := DR.ofNat_mul 2 2

theorem sixteen_eq_four_mul_four (DR : DiffRing) :
    DR.ofNat 16 = DR.mul (DR.ofNat 4) (DR.ofNat 4) := DR.ofNat_mul 4 4

theorem D_zero (DR : DiffRing) : DR.D DR.zero = DR.zero := by
  have h : DR.D (DR.add DR.zero DR.zero) = DR.add (DR.D DR.zero) (DR.D DR.zero) := DR.D_add _ _
  rw [DR.add_zero] at h
  apply DR.add_cancel_left (DR.D DR.zero)
  rw [DR.add_zero]
  exact h.symm

theorem D_one (DR : DiffRing) : DR.D DR.one = DR.zero := by
  have h := DR.D_mul DR.one DR.one
  rw [DR.one_mul, DR.mul_one, DR.one_mul] at h
  apply DR.add_cancel_left (DR.D DR.one)
  rw [DR.add_zero]
  exact h.symm

theorem D_ofNat (DR : DiffRing) (n : Nat) : DR.D (DR.ofNat n) = DR.zero := by
  induction n with
  | zero => exact DR.D_zero
  | succ k ih => simp [ofNat, DR.D_add, ih, DR.D_one, DR.add_zero]

theorem D_sub (DR : DiffRing) (a b : DR.R) :
    DR.D (DR.sub a b) = DR.sub (DR.D a) (DR.D b) := by
  rw [DR.sub_eq_add_neg, DR.D_add, DR.D_neg, ← DR.sub_eq_add_neg]

end DiffRing

/-! ## Section 2: Laguerre Turning-Point ODE ↔ Loop Riccati Equivalence -/

/-- **Cleared Laguerre Log-Derivative Residual in `X = N/P` (`laguerre_logderiv_ode`):**
    In ANY commutative `DiffRing` (with derivation `D = ∂_X`), given `X * P = N` and
    the logarithmic derivative substitution `Z = 1/2 + Y'/Y` (denominator-free: `2 Z Y = Y + 2 Y'`):
      `4 X Y · (Z' + Z² - Z + P) = 4 X Y'' - (X - 4 N) Y`.
    (Equivalence of vanishing requires cancellation of `4 X Y`; see `laguerre_logderiv_ode_iff`.) -/
theorem laguerre_logderiv_ode (DR : DiffRing) (X P N Y Z : DR.R)
    (hXP : DR.mul X P = N)
    (hlog : DR.mul (DR.ofNat 2) (DR.mul Z Y) = DR.add Y (DR.mul (DR.ofNat 2) (DR.D Y))) :
    DR.mul (DR.mul (DR.ofNat 4) X)
      (DR.mul Y (DR.add (DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z) P)) =
    DR.sub (DR.mul (DR.mul (DR.ofNat 4) X) (DR.D (DR.D Y)))
           (DR.mul (DR.sub X (DR.mul (DR.ofNat 4) N)) Y) := by
  -- Step 1: Set W = 2 Z - 1, so W * Y = 2 * D Y
  let W := DR.sub (DR.mul (DR.ofNat 2) Z) DR.one
  have hWY : DR.mul W Y = DR.mul (DR.ofNat 2) (DR.D Y) := by
    apply DR.add_cancel_left Y
    calc DR.add Y (DR.mul W Y)
        = DR.add Y (DR.sub (DR.mul (DR.mul (DR.ofNat 2) Z) Y) Y) := by
          simp only [W]; rw [DR.sub_mul, DR.one_mul]
      _ = DR.mul (DR.ofNat 2) (DR.mul Z Y) := by
          rw [DR.sub_eq_add_neg, DR.add_left_comm, DR.add_neg_cancel, DR.add_zero, DR.mul_assoc]
      _ = DR.add Y (DR.mul (DR.ofNat 2) (DR.D Y)) := hlog
  -- Step 2: Differentiate W * Y = 2 * D Y and multiply by 2
  have hDW : DR.D W = DR.mul (DR.ofNat 2) (DR.D Z) := by
    simp only [W]
    rw [DR.D_sub, DR.D_mul, DR.D_ofNat, DR.zero_mul, DR.zero_add, DR.D_one,
        DR.sub_eq_add_neg, DR.neg_zero, DR.add_zero]
  have h4DDY : DR.add (DR.mul (DR.ofNat 4) (DR.mul (DR.D Z) Y))
                      (DR.mul (DR.mul W W) Y) =
               DR.mul (DR.ofNat 4) (DR.D (DR.D Y)) := by
    have hd := congrArg DR.D hWY
    rw [DR.D_mul W Y, hDW, DR.D_mul (DR.ofNat 2) (DR.D Y), DR.D_ofNat, DR.zero_mul, DR.zero_add] at hd
    have hm := congrArg (DR.mul (DR.ofNat 2)) hd
    rw [DR.mul_add, ← DR.mul_assoc (DR.ofNat 2) (DR.ofNat 2), ← DR.four_eq_two_mul_two] at hm
    have h1 : DR.mul (DR.ofNat 2) (DR.mul (DR.mul (DR.ofNat 2) (DR.D Z)) Y) =
              DR.mul (DR.ofNat 4) (DR.mul (DR.D Z) Y) := by
      rw [← DR.mul_assoc, ← DR.mul_assoc, ← DR.four_eq_two_mul_two, DR.mul_assoc]
    have h2 : DR.mul (DR.ofNat 2) (DR.mul W (DR.D Y)) = DR.mul (DR.mul W W) Y := by
      calc DR.mul (DR.ofNat 2) (DR.mul W (DR.D Y))
          = DR.mul W (DR.mul (DR.ofNat 2) (DR.D Y)) := DR.mul_left_comm _ _ _
        _ = DR.mul W (DR.mul W Y) := by rw [← hWY]
        _ = DR.mul (DR.mul W W) Y := (DR.mul_assoc _ _ _).symm
    rw [h1, h2] at hm
    exact hm
  -- Step 3: Expand W² = (2 Z - 1)² = 4 Z² - 4 Z + 1
  have hWW : DR.mul W W = DR.add (DR.mul (DR.ofNat 4) (DR.sub (DR.mul Z Z) Z)) DR.one := by
    simp only [W]
    rw [DR.sub_mul, DR.mul_sub, DR.mul_sub, DR.one_mul, DR.mul_one, DR.one_mul]
    have h4Z2 : DR.mul (DR.mul (DR.ofNat 2) Z) (DR.mul (DR.ofNat 2) Z) =
                DR.mul (DR.ofNat 4) (DR.mul Z Z) := by
      calc DR.mul (DR.mul (DR.ofNat 2) Z) (DR.mul (DR.ofNat 2) Z)
          = DR.mul (DR.mul (DR.ofNat 2) (DR.ofNat 2)) (DR.mul Z Z) := by
            rw [DR.mul_assoc (DR.ofNat 2) Z, DR.mul_left_comm Z (DR.ofNat 2) Z, ← DR.mul_assoc]
        _ = DR.mul (DR.ofNat 4) (DR.mul Z Z) := by rw [← DR.four_eq_two_mul_two]
    have h4Z : DR.add (DR.neg (DR.mul (DR.ofNat 2) Z)) (DR.neg (DR.mul (DR.ofNat 2) Z)) =
               DR.neg (DR.mul (DR.ofNat 4) Z) := by
      rw [← DR.neg_add, ← DR.two_mul, ← DR.mul_assoc, ← DR.four_eq_two_mul_two]
    rw [h4Z2, DR.mul_sub, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg,
        DR.sub_eq_add_neg, DR.neg_add, DR.neg_neg]
    calc DR.add (DR.add (DR.mul (DR.ofNat 4) (DR.mul Z Z)) (DR.neg (DR.mul (DR.ofNat 2) Z)))
                (DR.add (DR.neg (DR.mul (DR.ofNat 2) Z)) DR.one)
        = DR.add (DR.add (DR.mul (DR.ofNat 4) (DR.mul Z Z))
                         (DR.add (DR.neg (DR.mul (DR.ofNat 2) Z)) (DR.neg (DR.mul (DR.ofNat 2) Z))))
                 DR.one := by
          rw [DR.add_assoc (DR.mul (DR.ofNat 4) (DR.mul Z Z)),
              ← DR.add_assoc (DR.neg (DR.mul (DR.ofNat 2) Z)) (DR.neg (DR.mul (DR.ofNat 2) Z)) DR.one,
              ← DR.add_assoc]
      _ = DR.add (DR.add (DR.mul (DR.ofNat 4) (DR.mul Z Z)) (DR.neg (DR.mul (DR.ofNat 4) Z))) DR.one := by
          rw [h4Z]
  -- Step 4: Combine into 4 Y (D Z + Z² - Z) + Y = 4 D² Y
  have hcore :
      DR.add (DR.mul (DR.ofNat 4) (DR.mul Y (DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z))) Y =
      DR.mul (DR.ofNat 4) (DR.D (DR.D Y)) := by
    rw [hWW, DR.add_mul, DR.one_mul] at h4DDY
    have hrearr :
        DR.mul (DR.ofNat 4) (DR.mul Y (DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z)) =
        DR.add (DR.mul (DR.ofNat 4) (DR.mul (DR.D Z) Y))
               (DR.mul (DR.mul (DR.ofNat 4) (DR.sub (DR.mul Z Z) Z)) Y) := by
      have hsub_assoc : DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z =
                        DR.add (DR.D Z) (DR.sub (DR.mul Z Z) Z) := by
        rw [DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.add_assoc]
      rw [hsub_assoc, DR.mul_add, DR.mul_add]
      congr 1
      · rw [DR.mul_comm Y (DR.D Z)]
      · rw [DR.mul_comm Y (DR.sub (DR.mul Z Z) Z), ← DR.mul_assoc]
    rw [hrearr, DR.add_assoc]
    exact h4DDY
  -- Step 5: Multiply by X and substitute X * P = N
  have hXcore := congrArg (DR.mul X) hcore
  rw [DR.mul_add] at hXcore
  have hLHS :
      DR.mul (DR.mul (DR.ofNat 4) X)
        (DR.mul Y (DR.add (DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z) P)) =
      DR.add (DR.mul X (DR.mul (DR.ofNat 4) (DR.mul Y (DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z))))
             (DR.mul (DR.mul (DR.ofNat 4) N) Y) := by
    rw [DR.mul_add Y, DR.mul_add (DR.mul (DR.ofNat 4) X)]
    congr 1
    · rw [DR.mul_comm (DR.ofNat 4) X, DR.mul_assoc]
    · calc DR.mul (DR.mul (DR.ofNat 4) X) (DR.mul Y P)
          = DR.mul (DR.mul (DR.ofNat 4) (DR.mul X P)) Y := by
            rw [DR.mul_comm Y P, ← DR.mul_assoc, DR.mul_assoc (DR.ofNat 4) X P]
        _ = DR.mul (DR.mul (DR.ofNat 4) N) Y := by rw [hXP]
  rw [hLHS]
  -- Move X*Y from hXcore to the RHS:
  have hX4 : DR.mul X (DR.mul (DR.ofNat 4) (DR.D (DR.D Y))) =
             DR.mul (DR.mul (DR.ofNat 4) X) (DR.D (DR.D Y)) := by
    rw [← DR.mul_assoc, DR.mul_comm X (DR.ofNat 4)]
  rw [hX4] at hXcore
  have hsolve :
      DR.mul X (DR.mul (DR.ofNat 4) (DR.mul Y (DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z))) =
      DR.sub (DR.mul (DR.mul (DR.ofNat 4) X) (DR.D (DR.D Y))) (DR.mul X Y) := by
    apply DR.add_cancel_right _ _ (DR.mul X Y)
    rw [hXcore, DR.sub_eq_add_neg, DR.add_assoc, DR.neg_add_cancel, DR.add_zero]
  rw [hsolve, DR.sub_mul, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg,
      DR.neg_add, DR.neg_neg, DR.add_assoc]

/-- **Cleared Laguerre ODE to `P`-Variable Loop DSE Residual (`laguerre_logderiv_ode_P`):**
    Connecting `D = ∂_X` to `∂_P` via the exact chain rule `N * ∂_X Z = -P² * ∂_P Z`
    (since `X = N / P ⇒ dX/dP = -N / P²`):
      `4 X Y · (N (Z - (P + Z²)) + P² ∂_P Z) = -N · (4 X Y'' - (X - 4 N) Y)`.
    (Equivalence of vanishing under unit hypotheses on `4 X Y` and `N` is `laguerre_logderiv_ode_iff`.) -/
theorem laguerre_logderiv_ode_P (DR : DiffRing) (X P N Y Z dP_Z : DR.R)
    (hXP : DR.mul X P = N)
    (hlog : DR.mul (DR.ofNat 2) (DR.mul Z Y) = DR.add Y (DR.mul (DR.ofNat 2) (DR.D Y)))
    (hchain : DR.mul N (DR.D Z) = DR.neg (DR.mul (DR.mul P P) dP_Z)) :
    DR.mul (DR.mul (DR.ofNat 4) X)
      (DR.mul Y (DR.add (DR.mul N (DR.sub Z (DR.add P (DR.mul Z Z))))
                        (DR.mul (DR.mul P P) dP_Z))) =
    DR.neg (DR.mul N (DR.sub (DR.mul (DR.mul (DR.ofNat 4) X) (DR.D (DR.D Y)))
                             (DR.mul (DR.sub X (DR.mul (DR.ofNat 4) N)) Y))) := by
  have h1 := laguerre_logderiv_ode DR X P N Y Z hXP hlog
  have hres :
      DR.add (DR.mul N (DR.sub Z (DR.add P (DR.mul Z Z)))) (DR.mul (DR.mul P P) dP_Z) =
      DR.neg (DR.mul N (DR.add (DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z) P)) := by
    have hP2 : DR.mul (DR.mul P P) dP_Z = DR.neg (DR.mul N (DR.D Z)) := by
      rw [hchain, DR.neg_neg]
    rw [hP2, ← DR.mul_neg, ← DR.mul_add, ← DR.mul_neg]
    congr 1
    rw [DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.neg_add, DR.neg_add, DR.neg_add,
        DR.neg_add, DR.neg_neg]
    -- Z + (-P + -(Z*Z)) + -(D Z) = (-(D Z) + -(Z*Z) + Z) + -P
    calc DR.add (DR.add Z (DR.add (DR.neg P) (DR.neg (DR.mul Z Z)))) (DR.neg (DR.D Z))
        = DR.add (DR.add (DR.neg (DR.D Z)) (DR.add (DR.neg (DR.mul Z Z)) Z)) (DR.neg P) := by
          rw [DR.add_comm (DR.neg P) (DR.neg (DR.mul Z Z)),
              ← DR.add_assoc Z (DR.neg (DR.mul Z Z)) (DR.neg P),
              DR.add_comm (DR.add Z (DR.neg (DR.mul Z Z))) (DR.neg P),
              DR.add_assoc (DR.neg P),
              DR.add_comm (DR.neg P),
              DR.add_comm (DR.add Z (DR.neg (DR.mul Z Z))) (DR.neg (DR.D Z)),
              DR.add_comm Z (DR.neg (DR.mul Z Z))]
      _ = DR.add (DR.add (DR.add (DR.neg (DR.D Z)) (DR.neg (DR.mul Z Z))) Z) (DR.neg P) := by
          rw [← DR.add_assoc (DR.neg (DR.D Z))]
  rw [hres, DR.mul_neg, DR.mul_neg]
  congr 1
  calc DR.mul (DR.mul (DR.ofNat 4) X)
         (DR.mul Y (DR.mul N (DR.add (DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z) P)))
      = DR.mul N (DR.mul (DR.mul (DR.ofNat 4) X)
          (DR.mul Y (DR.add (DR.sub (DR.add (DR.D Z) (DR.mul Z Z)) Z) P))) := by
        rw [DR.mul_left_comm Y N, DR.mul_left_comm (DR.mul (DR.ofNat 4) X) N]
    _ = DR.mul N (DR.sub (DR.mul (DR.mul (DR.ofNat 4) X) (DR.D (DR.D Y)))
                         (DR.mul (DR.sub X (DR.mul (DR.ofNat 4) N)) Y)) := by rw [h1]

/-- Equivalence (`↔`) form of `laguerre_logderiv_ode_P` whenever `4 X Y` and `N` are units. -/
theorem laguerre_logderiv_ode_iff (DR : DiffRing) (X P N Y Z dP_Z inv4XY invN : DR.R)
    (hXP : DR.mul X P = N)
    (hlog : DR.mul (DR.ofNat 2) (DR.mul Z Y) = DR.add Y (DR.mul (DR.ofNat 2) (DR.D Y)))
    (hchain : DR.mul N (DR.D Z) = DR.neg (DR.mul (DR.mul P P) dP_Z))
    (hu4XY : DR.mul (DR.mul (DR.mul (DR.ofNat 4) X) Y) inv4XY = DR.one)
    (huN : DR.mul N invN = DR.one) :
    DR.add (DR.mul N (DR.sub Z (DR.add P (DR.mul Z Z)))) (DR.mul (DR.mul P P) dP_Z) = DR.zero ↔
    DR.mul (DR.mul (DR.ofNat 4) X) (DR.D (DR.D Y)) = DR.mul (DR.sub X (DR.mul (DR.ofNat 4) N)) Y := by
  have hid := laguerre_logderiv_ode_P DR X P N Y Z dP_Z hXP hlog hchain
  rw [← DR.mul_assoc (DR.mul (DR.ofNat 4) X) Y] at hid
  rw [← DR.unit_mul_eq_zero_iff hu4XY, hid, DR.neg_eq_zero_iff,
      DR.unit_mul_eq_zero_iff huN, DR.sub_eq_zero_iff]

/-! ## Section 3: Exact Scaled Turning-Point ODE `(1 + 4 η² t) V_N'' = t V_N` -/

/-- Chain rule for second derivatives under constant rescaling `η` (`D η = 0`). -/
theorem chain_rule_second_deriv (DR : DiffRing) (η V Y1 Y2 : DR.R)
    (hDη : DR.D η = DR.zero)
    (hY1 : DR.mul η (DR.D V) = Y1)
    (hY2 : DR.mul η (DR.D Y1) = Y2) :
    DR.mul (DR.mul η η) (DR.D (DR.D V)) = Y2 := by
  have hd := congrArg DR.D hY1
  rw [DR.D_mul η (DR.D V), hDη, DR.zero_mul, DR.zero_add] at hd
  have hm := congrArg (DR.mul η) hd
  rw [← DR.mul_assoc, hY2] at hm
  exact hm

/-- Exact residual identity for the Laguerre turning-point scaling `η X = 4 N η + t` (`16 N η³ = 1`, `D η = 0`):
      `(1 + 4 η² t) D² V - t V = η · (4 X Y2 - (X - 4 N) V)`, where `Y1 = η D V`, `Y2 = η D Y1 = η² D² V`. -/
theorem scaled_turning_point_ode_residual (DR : DiffRing) (N η X t V Y1 Y2 : DR.R)
    (hη3 : DR.mul (DR.ofNat 16) (DR.mul N (DR.mul η (DR.mul η η))) = DR.one)
    (hX : DR.mul η X = DR.add (DR.mul (DR.ofNat 4) (DR.mul N η)) t)
    (hDη : DR.D η = DR.zero)
    (hY1 : DR.mul η (DR.D V) = Y1)
    (hY2 : DR.mul η (DR.D Y1) = Y2) :
    DR.sub (DR.mul (DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t))) (DR.D (DR.D V)))
           (DR.mul t V) =
    DR.mul η (DR.sub (DR.mul (DR.mul (DR.ofNat 4) X) Y2)
                     (DR.mul (DR.sub X (DR.mul (DR.ofNat 4) N)) V)) := by
  have hY2_eq : Y2 = DR.mul (DR.mul η η) (DR.D (DR.D V)) :=
    (chain_rule_second_deriv DR η V Y1 Y2 hDη hY1 hY2).symm
  have hη_sub : DR.mul η (DR.sub X (DR.mul (DR.ofNat 4) N)) = t := by
    rw [DR.mul_sub, hX]
    have hcomm : DR.mul η (DR.mul (DR.ofNat 4) N) = DR.mul (DR.ofNat 4) (DR.mul N η) := by
      rw [DR.mul_comm η, DR.mul_assoc]
    rw [hcomm, DR.sub_eq_add_neg, DR.add_comm (DR.mul (DR.ofNat 4) (DR.mul N η)) t,
        DR.add_assoc, DR.add_neg_cancel, DR.add_zero]
  have hterm1 :
      DR.mul η (DR.mul (DR.mul (DR.ofNat 4) X) Y2) =
      DR.mul (DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t))) (DR.D (DR.D V)) := by
    rw [hY2_eq]
    have hcoeff :
        DR.mul (DR.ofNat 4) (DR.mul (DR.mul η X) (DR.mul η η)) =
        DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t)) := by
      rw [hX, DR.add_mul, DR.mul_add]
      congr 1
      · calc DR.mul (DR.ofNat 4) (DR.mul (DR.mul (DR.ofNat 4) (DR.mul N η)) (DR.mul η η))
            = DR.mul (DR.mul (DR.ofNat 4) (DR.ofNat 4)) (DR.mul N (DR.mul η (DR.mul η η))) := by
              rw [DR.mul_assoc (DR.ofNat 4) (DR.mul N η), DR.mul_assoc N η,
                  ← DR.mul_assoc (DR.ofNat 4) (DR.ofNat 4)]
          _ = DR.mul (DR.ofNat 16) (DR.mul N (DR.mul η (DR.mul η η))) := by
              rw [← DR.sixteen_eq_four_mul_four]
          _ = DR.one := hη3
      · rw [DR.mul_comm t (DR.mul η η)]
    calc DR.mul η (DR.mul (DR.mul (DR.ofNat 4) X) (DR.mul (DR.mul η η) (DR.D (DR.D V))))
        = DR.mul (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η X) (DR.mul η η))) (DR.D (DR.D V)) := by
          rw [← DR.mul_assoc η (DR.mul (DR.ofNat 4) X),
              DR.mul_left_comm η (DR.ofNat 4) X,
              ← DR.mul_assoc (DR.mul (DR.ofNat 4) (DR.mul η X)) (DR.mul η η),
              DR.mul_assoc (DR.ofNat 4) (DR.mul η X) (DR.mul η η)]
      _ = DR.mul (DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t))) (DR.D (DR.D V)) := by
          rw [hcoeff]
  have hterm2 :
      DR.mul η (DR.mul (DR.sub X (DR.mul (DR.ofNat 4) N)) V) = DR.mul t V := by
    rw [← DR.mul_assoc, hη_sub]
  rw [DR.mul_sub, hterm1, hterm2]

/-- **Scaled Turning-Point ODE Equivalence (`scaled_turning_point_ode`, supporting Thm. 5.3):**
    Under `16 N η³ = 1`, `η X = 4 N η + t`, `D η = 0`, `Y1 = η D V`, and `Y2 = η D Y1`,
    `η` is automatically a unit in `DR`, yielding the exact equivalence:
      `(1 + 4 η² t) D² V = t V  ↔  4 X Y2 = (X - 4 N) V`.
    Notice the complete absence of any `O(η)` term: the first correction is `4 η² t = O(N^{-2/3})`. -/
theorem scaled_turning_point_ode (DR : DiffRing) (N η X t V Y1 Y2 : DR.R)
    (hη3 : DR.mul (DR.ofNat 16) (DR.mul N (DR.mul η (DR.mul η η))) = DR.one)
    (hX : DR.mul η X = DR.add (DR.mul (DR.ofNat 4) (DR.mul N η)) t)
    (hDη : DR.D η = DR.zero)
    (hY1 : DR.mul η (DR.D V) = Y1)
    (hY2 : DR.mul η (DR.D Y1) = Y2) :
    DR.mul (DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t))) (DR.D (DR.D V)) =
      DR.mul t V ↔
    DR.mul (DR.mul (DR.ofNat 4) X) Y2 =
      DR.mul (DR.sub X (DR.mul (DR.ofNat 4) N)) V := by
  have hres := scaled_turning_point_ode_residual DR N η X t V Y1 Y2 hη3 hX hDη hY1 hY2
  have hη_unit : DR.mul η (DR.mul (DR.ofNat 16) (DR.mul N (DR.mul η η))) = DR.one := by
    calc DR.mul η (DR.mul (DR.ofNat 16) (DR.mul N (DR.mul η η)))
        = DR.mul (DR.ofNat 16) (DR.mul N (DR.mul η (DR.mul η η))) := by
          rw [DR.mul_left_comm η (DR.ofNat 16), DR.mul_left_comm η N]
      _ = DR.one := hη3
  have hL := DR.sub_eq_zero_iff
    (DR.mul (DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t))) (DR.D (DR.D V)))
    (DR.mul t V)
  have hR := DR.sub_eq_zero_iff
    (DR.mul (DR.mul (DR.ofNat 4) X) Y2)
    (DR.mul (DR.sub X (DR.mul (DR.ofNat 4) N)) V)
  rw [← hL, ← hR, hres, DR.unit_mul_eq_zero_iff hη_unit]

/-- **Exact Finite-`N` Deformed Airy Riccati Identity (`scaled_loop_riccati_exact`):**
    Under `X = N/P = 4 N + t/η` (`16 N η³ = 1`), `Z = 1/2 - η U(t)`, and `∂_X Z = -η² ∂_t U`,
    the EXACT finite-`N` loop Riccati equation transforms identically into:
      `4 X η · (∂_X Z + Z² - Z + P) = (1 + 4 η² t) (U² - U') - t`,
    collapsing directly to the Airy Riccati ODE `U² - U' = t` as `η² → 0` with ZERO `O(η)` shift! -/
theorem scaled_loop_riccati_exact (DR : DiffRing) (N η X P t Z dX_Z U : DR.R)
    (hη3 : DR.mul (DR.ofNat 16) (DR.mul N (DR.mul η (DR.mul η η))) = DR.one)
    (hXP : DR.mul X P = N)
    (hX : DR.mul η X = DR.add (DR.mul (DR.ofNat 4) (DR.mul N η)) t)
    (hZ : DR.mul (DR.ofNat 2) Z = DR.sub DR.one (DR.mul (DR.ofNat 2) (DR.mul η U)))
    (hdZ : dX_Z = DR.neg (DR.mul (DR.mul η η) (DR.D U))) :
    DR.mul (DR.mul (DR.ofNat 4) (DR.mul X η))
           (DR.add (DR.sub (DR.add dX_Z (DR.mul Z Z)) Z) P) =
    DR.sub (DR.mul (DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t)))
                   (DR.sub (DR.mul U U) (DR.D U)))
           t := by
  -- Step 1: 4 (Z² - Z) = 4 η² U² - 1 (since 2Z - 1 = -2ηU)
  have h2Z1 : DR.sub (DR.mul (DR.ofNat 2) Z) DR.one = DR.neg (DR.mul (DR.ofNat 2) (DR.mul η U)) := by
    rw [hZ, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.add_comm DR.one, DR.add_assoc,
        DR.add_neg_cancel, DR.add_zero]
  have h4ZZ : DR.mul (DR.ofNat 4) (DR.sub (DR.mul Z Z) Z) =
              DR.sub (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U))) DR.one := by
    -- (2Z - 1)² = 4(Z² - Z) + 1 = (-2ηU)² = 4 η² U²
    have hsqL : DR.mul (DR.sub (DR.mul (DR.ofNat 2) Z) DR.one)
                       (DR.sub (DR.mul (DR.ofNat 2) Z) DR.one) =
                DR.add (DR.mul (DR.ofNat 4) (DR.sub (DR.mul Z Z) Z)) DR.one := by
      rw [DR.sub_mul, DR.mul_sub, DR.mul_sub, DR.one_mul, DR.mul_one, DR.one_mul]
      have h4Z2 : DR.mul (DR.mul (DR.ofNat 2) Z) (DR.mul (DR.ofNat 2) Z) =
                  DR.mul (DR.ofNat 4) (DR.mul Z Z) := by
        rw [DR.mul_assoc (DR.ofNat 2) Z, DR.mul_left_comm Z (DR.ofNat 2) Z,
            ← DR.mul_assoc, ← DR.four_eq_two_mul_two]
      have h4Z : DR.add (DR.neg (DR.mul (DR.ofNat 2) Z)) (DR.neg (DR.mul (DR.ofNat 2) Z)) =
                 DR.neg (DR.mul (DR.ofNat 4) Z) := by
        rw [← DR.neg_add, ← DR.two_mul, ← DR.mul_assoc, ← DR.four_eq_two_mul_two]
      rw [h4Z2, DR.mul_sub, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg,
          DR.sub_eq_add_neg, DR.neg_add, DR.neg_neg]
      calc DR.add (DR.add (DR.mul (DR.ofNat 4) (DR.mul Z Z)) (DR.neg (DR.mul (DR.ofNat 2) Z)))
                  (DR.add (DR.neg (DR.mul (DR.ofNat 2) Z)) DR.one)
          = DR.add (DR.add (DR.mul (DR.ofNat 4) (DR.mul Z Z))
                           (DR.add (DR.neg (DR.mul (DR.ofNat 2) Z)) (DR.neg (DR.mul (DR.ofNat 2) Z))))
                   DR.one := by
            rw [DR.add_assoc (DR.mul (DR.ofNat 4) (DR.mul Z Z)),
                ← DR.add_assoc (DR.neg (DR.mul (DR.ofNat 2) Z)) (DR.neg (DR.mul (DR.ofNat 2) Z)) DR.one,
                ← DR.add_assoc]
        _ = DR.add (DR.add (DR.mul (DR.ofNat 4) (DR.mul Z Z)) (DR.neg (DR.mul (DR.ofNat 4) Z))) DR.one := by
            rw [h4Z]
    have hsqR : DR.mul (DR.neg (DR.mul (DR.ofNat 2) (DR.mul η U)))
                       (DR.neg (DR.mul (DR.ofNat 2) (DR.mul η U))) =
                DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U)) := by
      rw [DR.neg_mul, DR.mul_neg, DR.neg_neg]
      calc DR.mul (DR.mul (DR.ofNat 2) (DR.mul η U)) (DR.mul (DR.ofNat 2) (DR.mul η U))
          = DR.mul (DR.mul (DR.ofNat 2) (DR.ofNat 2)) (DR.mul (DR.mul η U) (DR.mul η U)) := by
            rw [DR.mul_assoc (DR.ofNat 2) (DR.mul η U),
                DR.mul_left_comm (DR.mul η U) (DR.ofNat 2) (DR.mul η U), ← DR.mul_assoc]
        _ = DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U)) := by
            rw [← DR.four_eq_two_mul_two]
            congr 1
            rw [DR.mul_assoc η U, DR.mul_left_comm U η U, ← DR.mul_assoc]
    have heq : DR.add (DR.mul (DR.ofNat 4) (DR.sub (DR.mul Z Z) Z)) DR.one =
               DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U)) := by
      rw [← hsqL, h2Z1, hsqR]
    apply DR.add_cancel_right _ _ DR.one
    rw [heq, DR.sub_eq_add_neg, DR.add_assoc, DR.neg_add_cancel, DR.add_zero]
  -- Step 2: 4 (dX_Z + Z² - Z + P) = 4 η² (U² - D U) + (4 P - 1)
  have h4res :
      DR.mul (DR.ofNat 4) (DR.add (DR.sub (DR.add dX_Z (DR.mul Z Z)) Z) P) =
      DR.add (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.sub (DR.mul U U) (DR.D U))))
             (DR.sub (DR.mul (DR.ofNat 4) P) DR.one) := by
    have hrearr :
        DR.add (DR.sub (DR.add dX_Z (DR.mul Z Z)) Z) P =
        DR.add (DR.add dX_Z (DR.sub (DR.mul Z Z) Z)) P := by
      congr 1
      rw [DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.add_assoc]
    rw [hrearr, DR.mul_add, DR.mul_add, hdZ, DR.mul_neg, h4ZZ, DR.mul_sub, DR.mul_sub]
    rw [DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg]
    let a := DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U))
    let b := DR.neg (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.D U)))
    let c := DR.mul (DR.ofNat 4) P
    let d := DR.neg DR.one
    change DR.add (DR.add b (DR.add a d)) c = DR.add (DR.add a b) (DR.add c d)
    calc DR.add (DR.add b (DR.add a d)) c
        = DR.add (DR.add (DR.add a b) d) c := by
          rw [DR.add_left_comm b a d, ← DR.add_assoc a b d]
      _ = DR.add (DR.add a b) (DR.add c d) := by
          rw [DR.add_assoc (DR.add a b) d c, DR.add_comm d c]
  -- Step 3: Multiply by X * η using 4 η³ X = 1 + 4 η² t and X η (4 P - 1) = -t
  have h4η3X :
      DR.mul (DR.mul X η) (DR.mul (DR.ofNat 4) (DR.mul η η)) =
      DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t)) := by
    calc DR.mul (DR.mul X η) (DR.mul (DR.ofNat 4) (DR.mul η η))
        = DR.mul (DR.ofNat 4) (DR.mul (DR.mul η X) (DR.mul η η)) := by
          rw [DR.mul_comm X η, DR.mul_left_comm (DR.mul η X) (DR.ofNat 4)]
      _ = DR.mul (DR.ofNat 4) (DR.mul (DR.add (DR.mul (DR.ofNat 4) (DR.mul N η)) t) (DR.mul η η)) := by
          rw [hX]
      _ = DR.add (DR.mul (DR.ofNat 16) (DR.mul N (DR.mul η (DR.mul η η))))
                 (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t)) := by
          rw [DR.add_mul, DR.mul_add]
          congr 1
          · rw [DR.mul_assoc (DR.ofNat 4) (DR.mul N η), DR.mul_assoc N η,
                ← DR.mul_assoc (DR.ofNat 4) (DR.ofNat 4), ← DR.sixteen_eq_four_mul_four]
          · rw [DR.mul_comm t (DR.mul η η)]
      _ = DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t)) := by rw [hη3]
  have hXη4P1 : DR.mul (DR.mul X η) (DR.sub (DR.mul (DR.ofNat 4) P) DR.one) = DR.neg t := by
    rw [DR.mul_sub, DR.mul_one]
    have h1 : DR.mul (DR.mul X η) (DR.mul (DR.ofNat 4) P) = DR.mul (DR.ofNat 4) (DR.mul N η) := by
      calc DR.mul (DR.mul X η) (DR.mul (DR.ofNat 4) P)
          = DR.mul (DR.ofNat 4) (DR.mul (DR.mul X P) η) := by
            rw [DR.mul_left_comm (DR.mul X η) (DR.ofNat 4), DR.mul_assoc X η P,
                DR.mul_comm η P, ← DR.mul_assoc X P η]
        _ = DR.mul (DR.ofNat 4) (DR.mul N η) := by rw [hXP]
    rw [h1, DR.mul_comm X η, hX, DR.sub_eq_add_neg, DR.neg_add,
        ← DR.add_assoc, DR.add_neg_cancel, DR.zero_add]
  calc DR.mul (DR.mul (DR.ofNat 4) (DR.mul X η))
              (DR.add (DR.sub (DR.add dX_Z (DR.mul Z Z)) Z) P)
      = DR.mul (DR.mul X η) (DR.mul (DR.ofNat 4) (DR.add (DR.sub (DR.add dX_Z (DR.mul Z Z)) Z) P)) := by
        rw [DR.mul_comm (DR.ofNat 4) (DR.mul X η), DR.mul_assoc]
    _ = DR.add (DR.mul (DR.mul X η) (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.sub (DR.mul U U) (DR.D U)))))
               (DR.mul (DR.mul X η) (DR.sub (DR.mul (DR.ofNat 4) P) DR.one)) := by
        rw [h4res, DR.mul_add]
    _ = DR.sub (DR.mul (DR.add DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) t)))
                       (DR.sub (DR.mul U U) (DR.D U))) t := by
        rw [hXη4P1, ← DR.sub_eq_add_neg]
        congr 1
        rw [← DR.mul_assoc (DR.ofNat 4) (DR.mul η η), ← DR.mul_assoc, h4η3X]

/-! ## Section 4: Airy ODE ↔ Airy Riccati ODE & Loop–Redshift Unification (`q z = 1/(16 N)`) -/

/-- **Cleared Airy ODE–Riccati Identity (`airy_ode_riccati_equivalence`, supporting Thm. 5.4(i)):**
    Under the recessive log-derivative relation `U * V = -D V`:
      `V · (U² - U' - X) = V'' - X V`,
    so whenever `V` is cancellative/invertible, the Airy ODE `V'' = X V` is equivalent
    to the Airy Riccati ODE `U² - U' = X`. -/
theorem airy_ode_riccati_equivalence (DR : DiffRing) (X U V : DR.R)
    (hUV : DR.mul U V = DR.neg (DR.D V)) :
    DR.mul V (DR.sub (DR.sub (DR.mul U U) (DR.D U)) X) =
    DR.sub (DR.D (DR.D V)) (DR.mul X V) := by
  have hd := congrArg DR.D hUV
  rw [DR.D_mul U V, DR.D_neg] at hd
  have hDV : DR.D V = DR.neg (DR.mul U V) := by
    rw [← DR.neg_neg (DR.D V), ← hUV]
  have hUDV : DR.mul U (DR.D V) = DR.neg (DR.mul U (DR.mul U V)) := by
    rw [hDV, DR.mul_neg]
  have hDDV : DR.D (DR.D V) = DR.mul V (DR.sub (DR.mul U U) (DR.D U)) := by
    have hneg := congrArg DR.neg hd
    rw [DR.neg_neg, DR.neg_add, hUDV, DR.neg_neg] at hneg
    rw [← hneg, DR.mul_sub, DR.sub_eq_add_neg, DR.add_comm]
    congr 1
    · rw [DR.mul_comm V (DR.mul U U), DR.mul_assoc]
    · rw [DR.mul_comm V (DR.D U)]
  rw [DR.mul_sub, ← hDDV, DR.mul_comm V X]

/-- Exact depth-redshift boundary-layer residual identity:
    `4 * (F - F² - Plin - z dFs) = -4 η² (U² - U' - X)`. -/
theorem redshift_boundary_layer_residual (DR : DiffRing)
    (N q z η β ds X Plin F dFs U : DR.R)
    (hdict : DR.mul (DR.ofNat 16) (DR.mul N (DR.mul q z)) = DR.one)
    (hη3 : DR.mul η (DR.mul η η) = DR.mul q z)
    (hβz : DR.mul β z = η)
    (hPlin : DR.mul (DR.ofNat 4) Plin = DR.sub DR.one (DR.mul (DR.ofNat 4) (DR.mul q ds)))
    (hX : X = DR.mul β ds)
    (hF : DR.mul (DR.ofNat 2) F = DR.sub DR.one (DR.mul (DR.ofNat 2) (DR.mul η U)))
    (hdFs : dFs = DR.neg (DR.mul η (DR.mul β (DR.D U)))) :
    DR.mul (DR.ofNat 4) (DR.sub (DR.sub (DR.sub F (DR.mul F F)) Plin) (DR.mul z dFs)) =
    DR.neg (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.sub (DR.sub (DR.mul U U) (DR.D U)) X))) := by
  have hz_unit : DR.mul z (DR.mul (DR.ofNat 16) (DR.mul N q)) = DR.one := by
    calc DR.mul z (DR.mul (DR.ofNat 16) (DR.mul N q))
        = DR.mul (DR.ofNat 16) (DR.mul N (DR.mul q z)) := by
          rw [DR.mul_comm z, DR.mul_assoc (DR.ofNat 16), DR.mul_assoc N q z]
      _ = DR.one := hdict
  have hη2β : DR.mul (DR.mul η η) β = q := by
    apply DR.unit_left_cancel hz_unit
    calc DR.mul z (DR.mul (DR.mul η η) β)
        = DR.mul (DR.mul η η) (DR.mul β z) := by
          rw [DR.mul_comm z, DR.mul_assoc (DR.mul η η) β z]
      _ = DR.mul η (DR.mul η η) := by rw [hβz, DR.mul_comm (DR.mul η η) η]
      _ = DR.mul z q := by rw [hη3, DR.mul_comm]
  have h4FF : DR.mul (DR.ofNat 4) (DR.sub F (DR.mul F F)) =
              DR.sub DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U))) := by
    have h2sub2F : DR.sub (DR.ofNat 2) (DR.mul (DR.ofNat 2) F) =
                   DR.add DR.one (DR.mul (DR.ofNat 2) (DR.mul η U)) := by
      rw [hF, DR.ofNat_two, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.neg_add, DR.neg_neg,
          DR.add_assoc DR.one DR.one, ← DR.add_assoc DR.one (DR.neg DR.one),
          DR.add_neg_cancel, DR.zero_add]
    have hprodL : DR.mul (DR.mul (DR.ofNat 2) F) (DR.sub (DR.ofNat 2) (DR.mul (DR.ofNat 2) F)) =
                  DR.mul (DR.ofNat 4) (DR.sub F (DR.mul F F)) := by
      rw [DR.mul_sub, DR.mul_sub]
      congr 1
      · rw [DR.mul_comm (DR.ofNat 2) F, DR.mul_assoc F (DR.ofNat 2) (DR.ofNat 2),
            ← DR.four_eq_two_mul_two, DR.mul_comm]
      · rw [DR.mul_assoc (DR.ofNat 2) F, DR.mul_left_comm F (DR.ofNat 2) F,
            ← DR.mul_assoc, ← DR.four_eq_two_mul_two]
    have hprodR : DR.mul (DR.sub DR.one (DR.mul (DR.ofNat 2) (DR.mul η U)))
                         (DR.add DR.one (DR.mul (DR.ofNat 2) (DR.mul η U))) =
                  DR.sub DR.one (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U))) := by
      let A := DR.mul (DR.ofNat 2) (DR.mul η U)
      have hdiff : DR.mul (DR.sub DR.one A) (DR.add DR.one A) = DR.sub DR.one (DR.mul A A) := by
        rw [DR.sub_mul, DR.mul_add, DR.mul_add, DR.one_mul, DR.mul_one, DR.one_mul,
            DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.neg_add,
            DR.add_assoc DR.one A, ← DR.add_assoc A (DR.neg A), DR.add_neg_cancel, DR.zero_add]
      have hAA : DR.mul A A = DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U)) := by
        simp only [A]
        calc DR.mul (DR.mul (DR.ofNat 2) (DR.mul η U)) (DR.mul (DR.ofNat 2) (DR.mul η U))
            = DR.mul (DR.mul (DR.ofNat 2) (DR.ofNat 2)) (DR.mul (DR.mul η U) (DR.mul η U)) := by
              rw [DR.mul_assoc (DR.ofNat 2) (DR.mul η U),
                  DR.mul_left_comm (DR.mul η U) (DR.ofNat 2) (DR.mul η U), ← DR.mul_assoc]
          _ = DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U)) := by
              rw [← DR.four_eq_two_mul_two]
              congr 1
              rw [DR.mul_assoc η U, DR.mul_left_comm U η U, ← DR.mul_assoc]
      rw [hdiff, hAA]
    rw [← hprodL, h2sub2F, hF, hprodR]
  have h4qds : DR.mul (DR.ofNat 4) (DR.mul q ds) = DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) X) := by
    rw [hX, ← hη2β, DR.mul_assoc (DR.mul η η) β ds]
  have h4zdFs : DR.mul (DR.ofNat 4) (DR.mul z dFs) =
                DR.neg (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.D U))) := by
    rw [hdFs, DR.mul_neg, DR.mul_neg]
    congr 1
    congr 1
    calc DR.mul z (DR.mul η (DR.mul β (DR.D U)))
        = DR.mul η (DR.mul (DR.mul β z) (DR.D U)) := by
          rw [DR.mul_left_comm z η, ← DR.mul_assoc z β, DR.mul_comm z β]
      _ = DR.mul (DR.mul η η) (DR.D U) := by rw [hβz, ← DR.mul_assoc]
  rw [DR.mul_sub, DR.mul_sub, h4FF, hPlin, h4qds, h4zdFs]
  rw [DR.mul_sub, DR.mul_sub, DR.mul_sub, DR.mul_sub]
  let tU2 := DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.mul U U))
  let tDU := DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.D U))
  let tX  := DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) X)
  change DR.sub (DR.sub (DR.sub DR.one tU2) (DR.sub DR.one tX)) (DR.neg tDU) =
         DR.neg (DR.sub (DR.sub tU2 tDU) tX)
  rw [DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg,
      DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.neg_add, DR.neg_add, DR.neg_add,
      DR.neg_neg, DR.neg_neg]
  calc DR.add (DR.add (DR.add DR.one (DR.neg tU2)) (DR.add (DR.neg DR.one) tX)) tDU
      = DR.add (DR.add (DR.add DR.one (DR.neg DR.one)) (DR.add (DR.neg tU2) tX)) tDU := by
        congr 1
        rw [DR.add_assoc DR.one (DR.neg tU2), ← DR.add_assoc (DR.neg tU2) (DR.neg DR.one),
            DR.add_comm (DR.neg tU2) (DR.neg DR.one), DR.add_assoc (DR.neg DR.one),
            ← DR.add_assoc DR.one]
    _ = DR.add (DR.add (DR.neg tU2) tDU) tX := by
        rw [DR.add_neg_cancel, DR.zero_add, DR.add_assoc (DR.neg tU2),
            DR.add_comm tX tDU, ← DR.add_assoc]

/-- **Linearized Loop–Redshift Equivalence (`airy_riccati_unification`, supporting Thm. 5.4(i)):**
    In ANY commutative `DiffRing` (derivation `D = ∂_X`), under the dictionary
      `q z = 1 / (16 N)`  (`16 N q z = 1`),  `η³ = q z`,  `β z = η`,
    with linearized fold `P_lin = 1/4 - q (s - s₀)`, Airy coordinate `X = β (s - s₀)`,
    and scaled profile `F = 1/2 - η U(X)` (`∂_s F = -η β U' = -q ∂_P F`):
      1. Linearized depth-redshift boundary layer:  `F - F² - P_lin - z ∂_s F = 0  ↔  U² - U' = X`
      2. Linearized loop boundary layer (`P²` frozen at `1/16`):  `16 N (F - F² - P_lin) + ∂_P F = 0  ↔  U² - U' = X`
      3. Direct equivalence between the two linearized residuals. -/
theorem airy_riccati_unification (DR : DiffRing)
    (N q z η β ds X Plin F dFs dFP U : DR.R)
    (hdict : DR.mul (DR.ofNat 16) (DR.mul N (DR.mul q z)) = DR.one)
    (hη3 : DR.mul η (DR.mul η η) = DR.mul q z)
    (hβz : DR.mul β z = η)
    (hPlin : DR.mul (DR.ofNat 4) Plin = DR.sub DR.one (DR.mul (DR.ofNat 4) (DR.mul q ds)))
    (hX : X = DR.mul β ds)
    (hF : DR.mul (DR.ofNat 2) F = DR.sub DR.one (DR.mul (DR.ofNat 2) (DR.mul η U)))
    (hdFs : dFs = DR.neg (DR.mul η (DR.mul β (DR.D U))))
    (hdFP : dFs = DR.neg (DR.mul q dFP)) :
    (DR.sub (DR.sub (DR.sub F (DR.mul F F)) Plin) (DR.mul z dFs) = DR.zero ↔
     DR.sub (DR.sub (DR.mul U U) (DR.D U)) X = DR.zero) ∧
    (DR.add (DR.mul (DR.ofNat 16) (DR.mul N (DR.sub (DR.sub F (DR.mul F F)) Plin))) dFP = DR.zero ↔
     DR.sub (DR.sub (DR.mul U U) (DR.D U)) X = DR.zero) ∧
    (DR.sub (DR.sub (DR.sub F (DR.mul F F)) Plin) (DR.mul z dFs) = DR.zero ↔
     DR.add (DR.mul (DR.ofNat 16) (DR.mul N (DR.sub (DR.sub F (DR.mul F F)) Plin))) dFP = DR.zero) := by
  have hz_unit : DR.mul z (DR.mul (DR.ofNat 16) (DR.mul N q)) = DR.one := by
    calc DR.mul z (DR.mul (DR.ofNat 16) (DR.mul N q))
        = DR.mul (DR.ofNat 16) (DR.mul N (DR.mul q z)) := by
          rw [DR.mul_comm z, DR.mul_assoc (DR.ofNat 16), DR.mul_assoc N q z]
      _ = DR.one := hdict
  have hq_unit : DR.mul q (DR.mul (DR.ofNat 16) (DR.mul N z)) = DR.one := by
    calc DR.mul q (DR.mul (DR.ofNat 16) (DR.mul N z))
        = DR.mul (DR.ofNat 16) (DR.mul N (DR.mul q z)) := by
          rw [DR.mul_left_comm q (DR.ofNat 16), DR.mul_left_comm q N]
      _ = DR.one := hdict
  have h4_unit : DR.mul (DR.ofNat 4) (DR.mul (DR.ofNat 4) (DR.mul N (DR.mul q z))) = DR.one := by
    rw [← DR.mul_assoc, ← DR.sixteen_eq_four_mul_four]; exact hdict
  have hη2_unit : DR.mul (DR.mul η η) (DR.mul (DR.ofNat 16) (DR.mul N η)) = DR.one := by
    calc DR.mul (DR.mul η η) (DR.mul (DR.ofNat 16) (DR.mul N η))
        = DR.mul (DR.ofNat 16) (DR.mul N (DR.mul η (DR.mul η η))) := by
          rw [DR.mul_left_comm (DR.mul η η) (DR.ofNat 16), DR.mul_left_comm (DR.mul η η) N,
              DR.mul_comm (DR.mul η η) η]
      _ = DR.mul (DR.ofNat 16) (DR.mul N (DR.mul q z)) := by rw [hη3]
      _ = DR.one := hdict
  have h16Nq_unit : DR.mul (DR.mul (DR.ofNat 16) (DR.mul N q)) z = DR.one := by
    rw [DR.mul_comm]; exact hz_unit
  have hRedshift := redshift_boundary_layer_residual DR N q z η β ds X Plin F dFs U
                      hdict hη3 hβz hPlin hX hF hdFs
  have hLoopRed :
      DR.mul q (DR.add (DR.mul (DR.ofNat 16) (DR.mul N (DR.sub (DR.sub F (DR.mul F F)) Plin))) dFP) =
      DR.mul (DR.mul (DR.ofNat 16) (DR.mul N q))
             (DR.sub (DR.sub (DR.sub F (DR.mul F F)) Plin) (DR.mul z dFs)) := by
    have hqdFP : DR.mul q dFP = DR.neg dFs := by
      rw [hdFP, DR.neg_neg]
    rw [DR.mul_add, hqdFP, DR.mul_sub (DR.mul (DR.ofNat 16) (DR.mul N q)),
        DR.sub_eq_add_neg (DR.mul (DR.mul (DR.ofNat 16) (DR.mul N q)) _)]
    congr 1
    · rw [DR.mul_left_comm q (DR.ofNat 16), DR.mul_left_comm q N,
          ← DR.mul_assoc (DR.ofNat 16) N, ← DR.mul_assoc (DR.mul (DR.ofNat 16) N) q,
          DR.mul_assoc (DR.ofNat 16) N q]
    · congr 1
      rw [← DR.mul_assoc, h16Nq_unit, DR.one_mul]
  have hEq1 :
      DR.sub (DR.sub (DR.sub F (DR.mul F F)) Plin) (DR.mul z dFs) = DR.zero ↔
      DR.sub (DR.sub (DR.mul U U) (DR.D U)) X = DR.zero := by
    rw [← DR.unit_mul_eq_zero_iff h4_unit, hRedshift, DR.neg_eq_zero_iff,
        DR.unit_mul_eq_zero_iff h4_unit, DR.unit_mul_eq_zero_iff hη2_unit]
  have hEq3 :
      DR.sub (DR.sub (DR.sub F (DR.mul F F)) Plin) (DR.mul z dFs) = DR.zero ↔
      DR.add (DR.mul (DR.ofNat 16) (DR.mul N (DR.sub (DR.sub F (DR.mul F F)) Plin))) dFP = DR.zero := by
    rw [← DR.unit_mul_eq_zero_iff h16Nq_unit, ← hLoopRed, DR.unit_mul_eq_zero_iff hq_unit]
  exact ⟨hEq1, hEq3.symm.trans hEq1, hEq3⟩

/-- **First-Order Taylor Shift Residual (`redshift_first_subleading_residual`):**
    Expanding `4 (F - Plin - (F + z dFs)²)` for the first-order Taylor approximation
    yields `-4 η² (U² - U' - X) - 4 η³ (2 U U' + η (U')²)`.
    For the complete `O(η³)` subleading forcing including the second-order Taylor term
    `(1/2) z² F'' = -(1/2) η³ U''`, see `redshift_second_order_subleading_residual` below. -/
theorem redshift_first_subleading_residual (DR : DiffRing)
    (N q z η β ds X Plin F dFs U : DR.R)
    (hdict : DR.mul (DR.ofNat 16) (DR.mul N (DR.mul q z)) = DR.one)
    (hη3 : DR.mul η (DR.mul η η) = DR.mul q z)
    (hβz : DR.mul β z = η)
    (hPlin : DR.mul (DR.ofNat 4) Plin = DR.sub DR.one (DR.mul (DR.ofNat 4) (DR.mul q ds)))
    (hX : X = DR.mul β ds)
    (hF : DR.mul (DR.ofNat 2) F = DR.sub DR.one (DR.mul (DR.ofNat 2) (DR.mul η U)))
    (hdFs : dFs = DR.neg (DR.mul η (DR.mul β (DR.D U)))) :
    DR.mul (DR.ofNat 4)
      (DR.sub (DR.sub F Plin) (DR.mul (DR.add F (DR.mul z dFs)) (DR.add F (DR.mul z dFs)))) =
    DR.sub
      (DR.neg (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.sub (DR.sub (DR.mul U U) (DR.D U)) X))))
      (DR.mul (DR.ofNat 4)
        (DR.mul (DR.mul η (DR.mul η η))
          (DR.add (DR.mul (DR.ofNat 2) (DR.mul U (DR.D U)))
                  (DR.mul η (DR.mul (DR.D U) (DR.D U)))))) := by
  have hzdFs : DR.mul z dFs = DR.neg (DR.mul (DR.mul η η) (DR.D U)) := by
    rw [hdFs, DR.mul_neg]
    congr 1
    calc DR.mul z (DR.mul η (DR.mul β (DR.D U)))
        = DR.mul η (DR.mul (DR.mul β z) (DR.D U)) := by
          rw [DR.mul_left_comm z η, ← DR.mul_assoc z β, DR.mul_comm z β]
      _ = DR.mul (DR.mul η η) (DR.D U) := by rw [hβz, ← DR.mul_assoc]
  have hsplit :
      DR.sub (DR.sub F Plin) (DR.mul (DR.add F (DR.mul z dFs)) (DR.add F (DR.mul z dFs))) =
      DR.add
        (DR.sub (DR.sub (DR.sub F (DR.mul F F)) Plin) (DR.mul z dFs))
        (DR.sub (DR.mul (DR.sub DR.one (DR.mul (DR.ofNat 2) F)) (DR.mul z dFs))
                (DR.mul (DR.mul z dFs) (DR.mul z dFs))) := by
    let δ := DR.mul z dFs
    have hexp : DR.mul (DR.add F δ) (DR.add F δ) =
                DR.add (DR.add (DR.mul F F) (DR.mul (DR.mul (DR.ofNat 2) F) δ)) (DR.mul δ δ) := by
      rw [DR.add_mul F δ (DR.add F δ), DR.mul_add F F δ, DR.mul_add δ F δ,
          DR.mul_comm δ F, ← DR.add_assoc,
          DR.add_assoc (DR.mul F F), ← DR.two_mul (DR.mul F δ), ← DR.mul_assoc (DR.ofNat 2) F δ]
    rw [hexp, DR.sub_mul, DR.one_mul]
    rw [DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg,
        DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg,
        DR.neg_add, DR.neg_add]
    let A := DR.add F (DR.neg Plin)
    let B := DR.neg (DR.mul F F)
    let C := DR.neg (DR.mul (DR.mul (DR.ofNat 2) F) δ)
    let E := DR.neg (DR.mul δ δ)
    change DR.add A (DR.add (DR.add B C) E) =
           DR.add (DR.add (DR.add (DR.add F B) (DR.neg Plin)) (DR.neg δ))
                  (DR.add (DR.add δ C) E)
    have hAB : DR.add (DR.add F B) (DR.neg Plin) = DR.add A B := by
      simp only [A]; rw [DR.add_assoc F B, DR.add_comm B (DR.neg Plin), ← DR.add_assoc]
    rw [hAB]
    calc DR.add A (DR.add (DR.add B C) E)
        = DR.add (DR.add A B) (DR.add C E) := by
          rw [DR.add_assoc B C E, ← DR.add_assoc A B]
      _ = DR.add (DR.add (DR.add A B) (DR.add (DR.neg δ) δ)) (DR.add C E) := by
          rw [DR.neg_add_cancel, DR.add_zero]
      _ = DR.add (DR.add (DR.add A B) (DR.neg δ)) (DR.add (DR.add δ C) E) := by
          rw [← DR.add_assoc (DR.add A B) (DR.neg δ) δ,
              DR.add_assoc (DR.add (DR.add A B) (DR.neg δ)) δ (DR.add C E),
              ← DR.add_assoc δ C E]
  rw [hsplit, DR.mul_add, DR.sub_eq_add_neg (DR.neg _)]
  congr 1
  · exact redshift_boundary_layer_residual DR N q z η β ds X Plin F dFs U
            hdict hη3 hβz hPlin hX hF hdFs
  · rw [← DR.mul_neg]
    congr 1
    have h1sub2F : DR.sub DR.one (DR.mul (DR.ofNat 2) F) = DR.mul (DR.ofNat 2) (DR.mul η U) := by
      rw [hF, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.neg_add, DR.neg_neg,
          ← DR.add_assoc, DR.add_neg_cancel, DR.zero_add]
    rw [h1sub2F, hzdFs, DR.mul_neg, DR.neg_mul, DR.mul_neg, DR.neg_neg,
        DR.sub_eq_add_neg, ← DR.neg_add]
    congr 1
    rw [DR.mul_add]
    congr 1
    · calc DR.mul (DR.mul (DR.ofNat 2) (DR.mul η U)) (DR.mul (DR.mul η η) (DR.D U))
          = DR.mul (DR.ofNat 2) (DR.mul (DR.mul η U) (DR.mul (DR.mul η η) (DR.D U))) := DR.mul_assoc _ _ _
        _ = DR.mul (DR.ofNat 2) (DR.mul (DR.mul η (DR.mul η η)) (DR.mul U (DR.D U))) := by
            congr 1
            rw [DR.mul_assoc η U, DR.mul_left_comm U (DR.mul η η) (DR.D U), ← DR.mul_assoc η (DR.mul η η)]
        _ = DR.mul (DR.mul η (DR.mul η η)) (DR.mul (DR.ofNat 2) (DR.mul U (DR.D U))) :=
            DR.mul_left_comm _ _ _
    · calc DR.mul (DR.mul (DR.mul η η) (DR.D U)) (DR.mul (DR.mul η η) (DR.D U))
          = DR.mul (DR.mul (DR.mul η η) (DR.mul η η)) (DR.mul (DR.D U) (DR.D U)) := by
            rw [DR.mul_assoc (DR.mul η η) (DR.D U),
                DR.mul_left_comm (DR.D U) (DR.mul η η) (DR.D U),
                ← DR.mul_assoc (DR.mul η η) (DR.mul η η)]
        _ = DR.mul (DR.mul η (DR.mul η η)) (DR.mul η (DR.mul (DR.D U) (DR.D U))) := by
            rw [← DR.mul_assoc (DR.mul η η) η η, DR.mul_comm (DR.mul η η) η,
                DR.mul_assoc (DR.mul η (DR.mul η η)) η]

/-- **Complete Second-Order Taylor Shift Residual (`redshift_second_order_subleading_residual`):**
    Expanding the full second-order Taylor shift `F + z F' + h2` where `2 h2 = z² F''` and
    `F'' = -η β² U''` (`z² F'' = -η³ U''`) captures the complete `O(η³)` forcing term
    `η³ (2 U'' - 8 U U')` supporting Theorem 5.1 (eq. (5.7), `v' + 2 u v = -(1/2) u'' - 2 u u'`
    under the analytic dictionary `η = r ε`, `X = r t`, `U₀(X) = -u(X/r)/r`,
    `U = U₀ - η v(X/r)/r²`; the insertion of `v` and remainder bounds remain on paper):
      `4 (F - Plin - (F + z F' + h2)²) =`
      `-4 η² (U² - U' - X) + η³ (2 U'' - 8 U U') - 4 η⁴ U U'' - 4 (z F' + h2)²`. -/
theorem redshift_second_order_subleading_residual (DR : DiffRing)
    (N q z η β ds X Plin F dFs d2Fs h2 U : DR.R)
    (hdict : DR.mul (DR.ofNat 16) (DR.mul N (DR.mul q z)) = DR.one)
    (hη3 : DR.mul η (DR.mul η η) = DR.mul q z)
    (hβz : DR.mul β z = η)
    (hPlin : DR.mul (DR.ofNat 4) Plin = DR.sub DR.one (DR.mul (DR.ofNat 4) (DR.mul q ds)))
    (hX : X = DR.mul β ds)
    (hF : DR.mul (DR.ofNat 2) F = DR.sub DR.one (DR.mul (DR.ofNat 2) (DR.mul η U)))
    (hdFs : dFs = DR.neg (DR.mul η (DR.mul β (DR.D U))))
    (hd2Fs : d2Fs = DR.neg (DR.mul η (DR.mul (DR.mul β β) (DR.D (DR.D U)))))
    (hh2 : DR.mul (DR.ofNat 2) h2 = DR.mul (DR.mul z z) d2Fs) :
    let δ := DR.add (DR.mul z dFs) h2
    DR.mul (DR.ofNat 4) (DR.sub (DR.sub F Plin) (DR.mul (DR.add F δ) (DR.add F δ))) =
    DR.sub
      (DR.sub
        (DR.add
          (DR.neg (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η η) (DR.sub (DR.sub (DR.mul U U) (DR.D U)) X))))
          (DR.mul (DR.mul η (DR.mul η η))
            (DR.sub (DR.mul (DR.ofNat 2) (DR.D (DR.D U)))
                    (DR.mul (DR.ofNat 8) (DR.mul U (DR.D U))))))
        (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η (DR.mul η (DR.mul η η))) (DR.mul U (DR.D (DR.D U))))))
      (DR.mul (DR.ofNat 4) (DR.mul δ δ)) := by
  intro δ
  have hzdFs : DR.mul z dFs = DR.neg (DR.mul (DR.mul η η) (DR.D U)) := by
    rw [hdFs, DR.mul_neg]
    congr 1
    calc DR.mul z (DR.mul η (DR.mul β (DR.D U)))
        = DR.mul η (DR.mul (DR.mul β z) (DR.D U)) := by
          rw [DR.mul_left_comm z η, ← DR.mul_assoc z β, DR.mul_comm z β]
      _ = DR.mul (DR.mul η η) (DR.D U) := by rw [hβz, ← DR.mul_assoc]
  have h2h2 : DR.mul (DR.ofNat 2) h2 = DR.neg (DR.mul (DR.mul η (DR.mul η η)) (DR.D (DR.D U))) := by
    rw [hh2, hd2Fs, DR.mul_neg]
    congr 1
    calc DR.mul (DR.mul z z) (DR.mul η (DR.mul (DR.mul β β) (DR.D (DR.D U))))
        = DR.mul η (DR.mul (DR.mul (DR.mul β z) (DR.mul β z)) (DR.D (DR.D U))) := by
          rw [DR.mul_left_comm (DR.mul z z) η, ← DR.mul_assoc (DR.mul z z) (DR.mul β β)]
          congr 2
          calc DR.mul (DR.mul z z) (DR.mul β β)
              = DR.mul (DR.mul z β) (DR.mul z β) := by
                rw [DR.mul_assoc z z (DR.mul β β), DR.mul_left_comm z β β, ← DR.mul_assoc z β]
            _ = DR.mul (DR.mul β z) (DR.mul β z) := by rw [DR.mul_comm z β]
      _ = DR.mul (DR.mul η (DR.mul η η)) (DR.D (DR.D U)) := by rw [hβz, ← DR.mul_assoc]
  have h1sub2F : DR.sub DR.one (DR.mul (DR.ofNat 2) F) = DR.mul (DR.ofNat 2) (DR.mul η U) := by
    rw [hF, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.neg_add, DR.neg_neg,
        ← DR.add_assoc, DR.add_neg_cancel, DR.zero_add]
  have hsplit :
      DR.sub (DR.sub F Plin) (DR.mul (DR.add F δ) (DR.add F δ)) =
      DR.sub
        (DR.add
          (DR.sub (DR.sub (DR.sub F (DR.mul F F)) Plin) (DR.mul z dFs))
          (DR.add (DR.neg h2)
                  (DR.mul (DR.sub DR.one (DR.mul (DR.ofNat 2) F)) δ)))
        (DR.mul δ δ) := by
    have hexp : DR.mul (DR.add F δ) (DR.add F δ) =
                DR.add (DR.add (DR.mul F F) (DR.mul (DR.mul (DR.ofNat 2) F) δ)) (DR.mul δ δ) := by
      rw [DR.add_mul F δ (DR.add F δ), DR.mul_add F F δ, DR.mul_add δ F δ,
          DR.mul_comm δ F, ← DR.add_assoc,
          DR.add_assoc (DR.mul F F), ← DR.two_mul (DR.mul F δ), ← DR.mul_assoc (DR.ofNat 2) F δ]
    rw [hexp, DR.sub_mul, DR.one_mul]
    rw [DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg,
        DR.sub_eq_add_neg, DR.sub_eq_add_neg, DR.sub_eq_add_neg,
        DR.neg_add, DR.neg_add]
    let A := DR.add F (DR.neg Plin)
    let B := DR.neg (DR.mul F F)
    let C := DR.neg (DR.mul (DR.mul (DR.ofNat 2) F) δ)
    let E := DR.neg (DR.mul δ δ)
    have hAB : DR.add (DR.add F B) (DR.neg Plin) = DR.add A B := by
      simp only [A]; rw [DR.add_assoc F B, DR.add_comm B (DR.neg Plin), ← DR.add_assoc]
    change DR.add A (DR.add (DR.add B C) E) =
           DR.add (DR.add (DR.add (DR.add (DR.add F B) (DR.neg Plin)) (DR.neg (DR.mul z dFs)))
                          (DR.add (DR.neg h2) (DR.add δ C))) E
    rw [hAB]
    have hδcancel : DR.add (DR.add (DR.neg (DR.mul z dFs)) (DR.neg h2)) δ = DR.zero := by
      simp only [δ]
      rw [← DR.neg_add, DR.neg_add_cancel]
    calc DR.add A (DR.add (DR.add B C) E)
        = DR.add (DR.add (DR.add A B) C) E := by
          rw [DR.add_assoc B C E, ← DR.add_assoc A B, ← DR.add_assoc (DR.add A B) C E]
      _ = DR.add (DR.add (DR.add (DR.add A B)
            (DR.add (DR.add (DR.neg (DR.mul z dFs)) (DR.neg h2)) δ)) C) E := by
          rw [hδcancel, DR.add_zero]
      _ = DR.add (DR.add (DR.add (DR.add A B) (DR.neg (DR.mul z dFs)))
                         (DR.add (DR.neg h2) (DR.add δ C))) E := by
          congr 1
          rw [DR.add_assoc (DR.add A B) (DR.neg (DR.mul z dFs)),
              ← DR.add_assoc (DR.neg (DR.mul z dFs)) (DR.neg h2),
              ← DR.add_assoc (DR.add A B) (DR.add (DR.neg (DR.mul z dFs)) (DR.neg h2)),
              DR.add_assoc (DR.add (DR.add A B) (DR.add (DR.neg (DR.mul z dFs)) (DR.neg h2))) δ C,
              DR.add_assoc (DR.add A B) (DR.add (DR.neg (DR.mul z dFs)) (DR.neg h2)) (DR.add δ C),
              DR.add_assoc (DR.neg (DR.mul z dFs)) (DR.neg h2) (DR.add δ C),
              ← DR.add_assoc (DR.add A B) (DR.neg (DR.mul z dFs))]
  rw [hsplit, DR.mul_sub, DR.mul_add]
  congr 1
  have h4_eq : DR.ofNat 4 = DR.mul (DR.ofNat 2) (DR.ofNat 2) := by
    simp [DiffRing.ofNat, DR.zero_add, DR.mul_add, DR.mul_one, DR.add_assoc]
  have h8_eq : DR.ofNat 8 = DR.mul (DR.ofNat 4) (DR.ofNat 2) := by
    simp [DiffRing.ofNat, DR.zero_add, DR.mul_add, DR.mul_one, DR.add_assoc]
  have hred := redshift_boundary_layer_residual DR N q z η β ds X Plin F dFs U
                 hdict hη3 hβz hPlin hX hF hdFs
  rw [hred, h1sub2F, DR.mul_add, DR.mul_neg]
  have h4h2 : DR.neg (DR.mul (DR.ofNat 4) h2) =
              DR.mul (DR.mul η (DR.mul η η)) (DR.mul (DR.ofNat 2) (DR.D (DR.D U))) := by
    rw [h4_eq, DR.mul_assoc, h2h2, DR.mul_neg, DR.neg_neg,
        DR.mul_left_comm (DR.ofNat 2) (DR.mul η (DR.mul η η))]
  have h4cross :
      DR.mul (DR.ofNat 4) (DR.mul (DR.mul (DR.ofNat 2) (DR.mul η U)) δ) =
      DR.sub
        (DR.neg (DR.mul (DR.mul η (DR.mul η η)) (DR.mul (DR.ofNat 8) (DR.mul U (DR.D U)))))
        (DR.mul (DR.ofNat 4) (DR.mul (DR.mul η (DR.mul η (DR.mul η η))) (DR.mul U (DR.D (DR.D U))))) := by
    simp only [δ]
    rw [DR.mul_add (DR.mul (DR.ofNat 2) (DR.mul η U)), DR.mul_add (DR.ofNat 4)]
    rw [DR.sub_eq_add_neg]
    congr 1
    · rw [hzdFs, DR.mul_neg, DR.mul_neg]
      congr 1
      calc DR.mul (DR.ofNat 4) (DR.mul (DR.mul (DR.ofNat 2) (DR.mul η U)) (DR.mul (DR.mul η η) (DR.D U)))
          = DR.mul (DR.mul (DR.ofNat 4) (DR.ofNat 2)) (DR.mul (DR.mul η U) (DR.mul (DR.mul η η) (DR.D U))) := by
            rw [DR.mul_assoc (DR.ofNat 2) (DR.mul η U), ← DR.mul_assoc (DR.ofNat 4) (DR.ofNat 2)]
        _ = DR.mul (DR.ofNat 8) (DR.mul (DR.mul η (DR.mul η η)) (DR.mul U (DR.D U))) := by
            rw [← h8_eq]
            congr 1
            rw [DR.mul_assoc η U, DR.mul_left_comm U (DR.mul η η), ← DR.mul_assoc η (DR.mul η η)]
        _ = DR.mul (DR.mul η (DR.mul η η)) (DR.mul (DR.ofNat 8) (DR.mul U (DR.D U))) :=
            DR.mul_left_comm _ _ _
    · calc DR.mul (DR.ofNat 4) (DR.mul (DR.mul (DR.ofNat 2) (DR.mul η U)) h2)
          = DR.mul (DR.ofNat 4) (DR.mul (DR.mul η U) (DR.mul (DR.ofNat 2) h2)) := by
            congr 1
            rw [DR.mul_assoc (DR.ofNat 2), DR.mul_left_comm (DR.ofNat 2) (DR.mul η U)]
        _ = DR.neg (DR.mul (DR.ofNat 4)
              (DR.mul (DR.mul η U) (DR.mul (DR.mul η (DR.mul η η)) (DR.D (DR.D U))))) := by
            rw [h2h2, DR.mul_neg, DR.mul_neg]
        _ = DR.neg (DR.mul (DR.ofNat 4)
              (DR.mul (DR.mul η (DR.mul η (DR.mul η η))) (DR.mul U (DR.D (DR.D U))))) := by
            congr 2
            rw [DR.mul_assoc η U, DR.mul_left_comm U (DR.mul η (DR.mul η η)),
                ← DR.mul_assoc η (DR.mul η (DR.mul η η))]
  rw [h4h2, h4cross]
  rw [DR.sub_eq_add_neg (DR.neg (DR.mul (DR.mul η (DR.mul η η)) _)),
      DR.sub_eq_add_neg (DR.add _ _),
      DR.sub_eq_add_neg (DR.mul (DR.ofNat 2) _),
      DR.mul_add (DR.mul η (DR.mul η η)), DR.mul_neg,
      ← DR.add_assoc, ← DR.add_assoc, ← DR.add_assoc]

end PrimeLeaf2
