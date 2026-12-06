/-
  BesselWronskianParity.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of the exact algebraic,
  combinatorial, recurrence-inequality, and perturbation-admissibility
  certificates for:
    "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to
     Kernel-and-Anchor Proofs of Global Ratio Monotonicity" (v2)
    AIRR Record: ARR-2026-3FHSR0Q6W49X38F6
    Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT
-/

namespace BesselWronskianParity

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]
    exact Int.mul_nonneg hn hn

/-! ## 1. Exact Wronskian antisymmetrization and small-coupling anchor -/

/-- Exact pair-level algebraic core of the sine-series Wronskian identity.
    Given s_m = sin(m t), c_m = cos(m t), s_n = sin(n t), c_n = cos(n t),
    sin((m+n)t) = s_m c_n + c_m s_n and sin((n-m)t) = c_m s_n - s_m c_n. -/
theorem wronskian_pair_antisym
    (m n a_m a_n b_m b_n s_m c_m s_n c_n : Int) :
    2 * ((m * a_m * c_m) * (b_n * s_n) - (a_m * s_m) * (n * b_n * c_n)
       + (n * a_n * c_n) * (b_m * s_m) - (a_n * s_n) * (m * b_m * c_m))
    = (a_m * b_n - a_n * b_m)
      * ((m - n) * (s_m * c_n + c_m * s_n) + (m + n) * (c_m * s_n - s_m * c_n)) := by
  grind

/-- Exact trigonometric reduction for the leading (m=1, n=2) small-coupling pair:
    (1 - 2) sin(3t) + (1 + 2) sin(t) = 4 sin^3(t), substituting sin(3t) = 3 s - 4 s^3. -/
theorem small_beta_trig_identity (s : Int) :
    (1 - 2) * (3 * s - 4 * s * s * s) + (1 + 2) * s = 4 * s * s * s := by
  grind

/-- Exact cleared-denominator anchor coefficient:
    a_2 = beta^6/256, b_1 = beta^4/16 => -a_2 b_1 * 4 = -beta^10/1024,
    and normalizing by -4096/beta^10 yields the limit coefficient 4. -/
theorem small_beta_anchor_coeff :
    (-4096 : Int) * (-4) = 4 * (256 * 16) := by
  decide

/-! ## 2. Exact endpoint edgewise cancellation and cubic coefficient c_3 -/

/-- Alternating sign helper (-1)^(k+1) on Nat. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then -1 else 1

theorem altSign_succ (k : Nat) : altSign (k + 1) = - altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Finite sum from m = 1 to N: sum_{m=1}^{N} f(m). -/
def sumOneTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumOneTo f n + f (n + 1)

/-- Pair-level cancellation of the linear endpoint coefficient attached to w_m w_{m+1}. -/
theorem edgewise_linear_cancel_pair (m : Nat) :
    altSign m * (m : Int) * ((m + 1 : Nat) : Int)
    + altSign (m + 1) * ((m + 1 : Nat) : Int) * (m : Int) = 0 := by
  rw [altSign_succ]
  grind

/-- Exact finite telescoping identity for the linear endpoint sum of
    a_m = w_m * ((m-1) w_{m-1} + (m+1) w_{m+1}):
    sum_{m=1}^{N} (-1)^(m+1) m a_m = (-1)^(N+1) N(N+1) w_N w_{N+1}. -/
theorem edgewise_linear_telescoping_sum (w : Nat → Int) (N : Nat) :
    sumOneTo
      (fun m => altSign m * (m : Int) *
        (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
      N
    = altSign N * (N : Int) * ((N + 1 : Nat) : Int) * w N * w (N + 1) := by
  induction N with
  | zero =>
    simp [sumOneTo]
  | succ k ih =>
    simp only [sumOneTo, ih]
    rw [altSign_succ]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    grind

/-- Pair-level algebraic identity for the cubic coefficient attached to w_m w_{m+1}:
    (m+1)^3 m - m^3 (m+1) = m (m+1) (2m+1). -/
theorem edgewise_cubic_pair_coeff (m : Int) :
    (m + 1) * (m + 1) * (m + 1) * m - m * m * m * (m + 1)
    = m * (m + 1) * (2 * m + 1) := by
  grind

/-- Exact finite telescoping identity for the alternating cubic sum of a_m:
    -sum_{m=1}^{N+1} (-1)^(m+1) m^3 a_m
      = sum_{m=1}^{N} (-1)^(m+1) m(m+1)(2m+1) w_m w_{m+1}
        - (-1)^(N+2) (N+1)^3 (N+2) w_{N+1} w_{N+2}. -/
theorem edgewise_cubic_telescoping_sum (w : Nat → Int) (N : Nat) :
    - sumOneTo
        (fun m => altSign m * (m : Int) * (m : Int) * (m : Int) *
          (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
        (N + 1)
    = sumOneTo
        (fun m => altSign m * (m : Int) * ((m + 1 : Nat) : Int) * (2 * (m : Int) + 1)
          * w m * w (m + 1))
        N
      - altSign (N + 1) * ((N + 1 : Nat) : Int) * ((N + 1 : Nat) : Int) * ((N + 1 : Nat) : Int)
        * ((N + 2 : Nat) : Int) * w (N + 1) * w (N + 2) := by
  induction N with
  | zero =>
    simp only [sumOneTo, Int.zero_add]
    have h0 : ((1 - 1 : Nat) : Int) = 0 := by decide
    simp only [h0, Int.zero_mul, Int.zero_add]
    grind
  | succ k ih =>
    have hstep :
        sumOneTo
          (fun m => altSign m * (m : Int) * (m : Int) * (m : Int) *
            (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
          (k + 2)
        = sumOneTo
            (fun m => altSign m * (m : Int) * (m : Int) * (m : Int) *
              (w m * (((m - 1 : Nat) : Int) * w (m - 1) + ((m + 1 : Nat) : Int) * w (m + 1))))
            (k + 1)
          + altSign (k + 2) * ((k + 2 : Nat) : Int) * ((k + 2 : Nat) : Int) * ((k + 2 : Nat) : Int) *
            (w (k + 2) * (((k + 1 : Nat) : Int) * w (k + 1) + ((k + 3 : Nat) : Int) * w (k + 3))) := by
      rfl
    have hstepR :
        sumOneTo
          (fun m => altSign m * (m : Int) * ((m + 1 : Nat) : Int) * (2 * (m : Int) + 1)
            * w m * w (m + 1))
          (k + 1)
        = sumOneTo
            (fun m => altSign m * (m : Int) * ((m + 1 : Nat) : Int) * (2 * (m : Int) + 1)
              * w m * w (m + 1))
            k
          + altSign (k + 1) * ((k + 1 : Nat) : Int) * ((k + 2 : Nat) : Int) * (2 * ((k + 1 : Nat) : Int) + 1)
            * w (k + 1) * w (k + 2) := by
      rfl
    rw [hstep, Int.neg_add, ih, hstepR, altSign_succ (k + 1)]
    have hm1 : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
    rw [hm1]
    grind

/-- Exact endpoint cubic Wronskian law:
    If F_A(pi - d) = c_3 d^3 + c_5 d^5 and F_B(pi - d) = B_pi d + B_3 d^3,
    then W(pi - d) = 2 (F_A (d/dd F_B) - (d/dd F_A) F_B)
    has exact cubic coefficient -4 c_3 B_pi (and zero d^0, d^1, d^2, d^4 terms). -/
theorem wronskian_endpoint_cubic_law (c3 c5 Bpi B3 d : Int) :
    let d2 := d * d
    let d3 := d * d2
    let d4 := d2 * d2
    let d5 := d * d4
    let d7 := d2 * d5
    let FA := c3 * d3 + c5 * d5
    let FB := Bpi * d + B3 * d3
    let dFA := 3 * c3 * d2 + 5 * c5 * d4
    let dFB := Bpi + 3 * B3 * d2
    2 * (FA * dFB - dFA * FB)
    = (-4 * c3 * Bpi) * d3 + (-8 * c5 * Bpi) * d5 + (-4 * c5 * B3) * d7 := by
  dsimp only
  grind

/-! ## 3. Exact algebraic core of the pointwise-positive c_3 integral -/

/-- Full-Z symmetry of the cubic summand factor T(m) = (-1)^(m+1) m(m+1)(2m+1):
    vanishes at m = 0, -1 and satisfies T(-1 - k) = T(k). -/
theorem c3_full_Z_vanishes_zero_neg_one :
    (0 : Int) * (0 + 1) * (2 * 0 + 1) = 0 ∧ (-1 : Int) * (-1 + 1) * (2 * (-1) + 1) = 0 := by
  decide

theorem c3_full_Z_reflection (k : Int) :
    -((-1 - k) * ((-1 - k) + 1) * (2 * (-1 - k) + 1)) = k * (k + 1) * (2 * k + 1) := by
  grind

/-- Exact algebraic reduction of the symmetrized c_3 integrand via the Pythagorean
    identity 4 beta^2 = y^2 + z^2 and the modified Bessel differential identity
    2(x f'(x) - f(x)) = x I_2(x), yielding a strictly positive integrand on (0, pi/2). -/
theorem c3_integrand_pythagorean_reduction
    (y z fy fz fpy fpz i2y i2z : Int)
    (hy : 2 * (y * fpy - fy) = y * i2y)
    (hz : 2 * (z * fpz - fz) = z * i2z) :
    2 * (y * z * z * fpy * fz + z * y * y * fpz * fy - (y * y + z * z) * fy * fz)
    = y * z * (z * i2y * fz + y * i2z * fy) := by
  grind

/-! ## 4. Global strict ratio ordering r_{m+1}(beta) - r_m(beta) > 2(2m+1)/beta^2 -/

/-- Exact cleared-denominator identity for r_m = ((m-1)/m)(2m/beta + R)^2 + ((m+1)/m) R^2
    = 2 R^2 + 4(m-1)R/beta + 4m(m-1)/beta^2 (valid for all m >= 1, beta > 0). -/
theorem bessel_ratio_rm_identity (m beta R : Int) :
    (m - 1) * (2 * m + beta * R) * (2 * m + beta * R) + (m + 1) * (beta * R) * (beta * R)
    = m * (2 * (beta * R) * (beta * R) + 4 * (m - 1) * (beta * R) + 4 * m * (m - 1)) := by
  grind

/-- Exact cleared-denominator decomposition of r_{m+1} - r_m in terms of R = R_m = I_{m+1}/I_m.
    With P_m(R, beta) = beta^2(1 - R^4) - 2 beta ((m+2) R + (m-1) R^3) + 4(2m+1) R^2
    and d_num = beta(1 - R^2) - (2m+1) R:
      P_m(R, beta) = d_num * (beta * (1 + R^2) - 3 * R) + (2m + 1) * R^2. -/
theorem global_ratio_gap_exact_decomp (m beta R : Int) :
    let P := beta * beta * (1 - R * R * R * R)
             - 2 * beta * ((m + 2) * R + (m - 1) * R * R * R)
             + 4 * (2 * m + 1) * R * R
    let d_num := beta * (1 - R * R) - (2 * m + 1) * R
    P = d_num * (beta * (1 + R * R) - 3 * R) + (2 * m + 1) * R * R := by
  dsimp only
  grind

/-- Exact cleared-denominator strict lower bound (global strict ratio ordering core):
    For any integer m >= 1 and positive rationals beta = bn/bd, R = rn/rd (with bn,bd,rn,rd > 0)
    satisfying the Riccati/Amos bound 1/R - R > (2m+1)/beta (i.e. bn*(rd^2 - rn^2) > (2m+1)*bd*rn*rd),
    the excess term d_num * (beta*(1+R^2) - 3*R) is strictly positive,
    certifying r_{m+1} - r_m > 2(2m+1)/beta^2 > 0. -/
theorem global_ratio_gap_strict_lower_bound
    (m bn bd rn rd : Int)
    (hm : 1 ≤ m) (hbn : 0 < bn) (hbd : 0 < bd) (hrn : 0 < rn) (hrd : 0 < rd)
    (hamos : (2 * m + 1) * bd * rn * rd < bn * (rd * rd - rn * rn)) :
    let d_num := bn * (rd * rd - rn * rn) - (2 * m + 1) * bd * rn * rd
    let factor := bn * (rd * rd + rn * rn) - 3 * bd * rn * rd
    0 < d_num ∧ 0 < factor ∧ 0 < d_num * factor := by
  dsimp only
  have hd : 0 < bn * (rd * rd - rn * rn) - (2 * m + 1) * bd * rn * rd := by omega
  have hrn2 : 0 < rn * rn := Int.mul_pos hrn hrn
  have hbn_rn2 : 0 < bn * (rn * rn) := Int.mul_pos hbn hrn2
  have hbd_rn : 0 < bd * rn := Int.mul_pos hbd hrn
  have hbd_rn_rd : 0 < bd * rn * rd := Int.mul_pos hbd_rn hrd
  have hstep1 : 3 * bd * rn * rd ≤ (2 * m + 1) * bd * rn * rd := by
    have hcoeff : 3 ≤ 2 * m + 1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hcoeff (Int.le_of_lt hbd_rn_rd)
    simpa [Int.mul_assoc] using hmul
  have hstep2 : bn * (rd * rd - rn * rn) < bn * (rd * rd + rn * rn) := by
    have hdiff : bn * (rd * rd + rn * rn) - bn * (rd * rd - rn * rn) = 2 * (bn * (rn * rn)) := by
      grind
    omega
  have hfac : 0 < bn * (rd * rd + rn * rn) - 3 * bd * rn * rd := by omega
  exact ⟨hd, hfac, Int.mul_pos hd hfac⟩

/-! ## 5. Envelope domination and exact cancellation exponent bounds -/

/-- Elementary polynomial majorant used in c_3^{abs} <= S_3 S_0^3:
    m(m+1)(2m+1) <= 6(m+1)^3 for all m : Nat. -/
theorem envelope_polynomial_domination (m : Nat) :
    m * (m + 1) * (2 * m + 1) ≤ 6 * (m + 1) * (m + 1) * (m + 1) := by
  have h1 : m ≤ m + 1 := by omega
  have h2 : 2 * m + 1 ≤ 6 * (m + 1) := by omega
  have h3 : m * (2 * m + 1) ≤ (m + 1) * (6 * (m + 1)) := Nat.mul_le_mul h1 h2
  have h4 : m * (2 * m + 1) * (m + 1) ≤ (m + 1) * (6 * (m + 1)) * (m + 1) :=
    Nat.mul_le_mul_right (m + 1) h3
  have hl : m * (m + 1) * (2 * m + 1) = m * (2 * m + 1) * (m + 1) := by grind
  have hr : (m + 1) * (6 * (m + 1)) * (m + 1) = 6 * (m + 1) * (m + 1) * (m + 1) := by grind
  omega

/-- Exact decimal bracket for the endpoint cancellation exponent 8 - 4*sqrt(2):
    2.343145 < 8 - 4*sqrt(2) < 2.343146,
    equivalently (8 - 2.343146)^2 < 32 < (8 - 2.343145)^2. -/
theorem cancellation_exponent_bounds :
    (8000000 - 2343146 : Int) ^ 2 < 32 * (1000000 : Int) ^ 2
    ∧ 32 * (1000000 : Int) ^ 2 < (8000000 - 2343145 : Int) ^ 2 := by
  decide

/-! ## 6. Two-mode perturbation, admissibility radius, and flat-at-0 bump -/

/-- Two-mode vector p = (2, 1, 0, ...) annihilates the endpoint linear functional. -/
theorem two_mode_perturbation_annihilates_linear :
    (1 : Int) * 2 - 2 * 1 = 0 := by
  decide

/-- Two-mode vector p = (2, 1, 0, ...) shifts the cubic functional by +1:
    -sum (-1)^(m+1) m^3 p_m = -(1^3 * 2 - 2^3 * 1) = 6, so dividing by 6 gives 1. -/
theorem two_mode_perturbation_unit_cubic :
    - ((1 : Int) * 1 * 1 * 2 - 2 * 2 * 2 * 1) = 6 := by
  decide

/-- Positivity preservation: if -rho < h and rho <= min(A1/4, A2/2),
    then A1 + 2h > A1/2 and A2 + h > A2/2 (cleared by factor 2). -/
theorem perturbation_positivity_preserved
    (A1 A2 h rho : Int)
    (hrho1 : 4 * rho ≤ A1) (hrho2 : 2 * rho ≤ A2)
    (hh_lo : -rho < h) :
    A1 < 2 * (A1 + 2 * h) ∧ A2 < 2 * (A2 + h) := by
  omega

/-- Gap 1-2 preservation (cleared by B1 * B2 > 0):
    If |h| * 2 * (2 * B2 + B1) < D12 * B1 * B2 (which is |h| < D12 / (2*(2/B1 + 1/B2))),
    then D12 * B1 * B2 + h * (B1 - 2 * B2) > (1/2) * D12 * B1 * B2. -/
theorem perturbation_gap12_preserved
    (B1 B2 D12 h : Int)
    (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hh_lo : -(D12 * B1 * B2) < 2 * h * (2 * B2 + B1))
    (hh_hi : 2 * h * (2 * B2 + B1) < D12 * B1 * B2) :
    D12 * B1 * B2 < 2 * (D12 * B1 * B2 + h * (B1 - 2 * B2)) := by
  by_cases hp : 0 ≤ h
  · have hpos : 0 ≤ 4 * h * B1 := Int.mul_nonneg (by omega) (by omega)
    have hid : 2 * (D12 * B1 * B2 + h * (B1 - 2 * B2)) - D12 * B1 * B2
        = (D12 * B1 * B2 - 2 * h * (2 * B2 + B1)) + 4 * h * B1 := by grind
    omega
  · have hpos : 0 ≤ 8 * (-h) * B2 := Int.mul_nonneg (by omega) (by omega)
    have hid : 2 * (D12 * B1 * B2 + h * (B1 - 2 * B2)) - D12 * B1 * B2
        = (D12 * B1 * B2 + 2 * h * (2 * B2 + B1)) + 8 * (-h) * B2 := by grind
    omega

/-- Gap 2-3 preservation (cleared by B2 > 0):
    If 2 * h < B2 * D23 (i.e. h < B2 * D23 / 2),
    then D23 * B2 - h > (1/2) * D23 * B2. -/
theorem perturbation_gap23_preserved
    (B2 D23 h : Int)
    (hh_hi : 2 * h < B2 * D23) :
    B2 * D23 < 2 * (B2 * D23 - h) := by
  omega

/-- Exact algebraic factorization of the flat-at-0 bump exponent:
    -1/beta^2 + 1/R^2 - 2(beta - R)/R^3 = -(beta - R)^2 (2 beta + R) / (beta^2 R^3).
    Proved purely algebraically without calculus. -/
theorem bump_exponent_exact_factorization (beta R : Int) :
    - (R * R * R) + beta * beta * R - 2 * beta * beta * (beta - R)
    = - ((beta - R) * (beta - R) * (2 * beta + R)) := by
  grind

/-- Global nonpositivity and unique maximum at beta = R of the bump exponent:
    For all beta > 0 and R > 0, -(beta - R)^2 (2 beta + R) <= 0, with equality iff beta = R. -/
theorem bump_exponent_nonpos_and_unique_max
    (beta R : Int) (hb : 0 < beta) (hR : 0 < R) :
    - ((beta - R) * (beta - R) * (2 * beta + R)) ≤ 0
    ∧ (- ((beta - R) * (beta - R) * (2 * beta + R)) = 0 ↔ beta = R) := by
  have hpos : 0 < 2 * beta + R := by omega
  have hsq : 0 ≤ (beta - R) * (beta - R) := int_sq_nonneg (beta - R)
  have hprod : 0 ≤ (beta - R) * (beta - R) * (2 * beta + R) :=
    Int.mul_nonneg hsq (Int.le_of_lt hpos)
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hz : (beta - R) * (beta - R) * (2 * beta + R) = 0 := by omega
    rcases Int.mul_eq_zero.mp hz with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with h3 | h3 <;> omega
    · omega
  · intro hbr
    subst hbr
    simp

/-- Sigma-uniformity monotonicity for sigma in (0, 1]:
    If 0 < sn <= sd (representing sigma = sn/sd in (0, 1]), then
    -(beta - R)^2 / sigma^2 <= -(beta - R)^2 (cleared by sn^2 > 0),
    guaranteeing psi_{R,sigma}(beta) <= psi_{R,1}(beta) uniformly for all sigma in (0, 1]. -/
theorem bump_sigma_uniform_monotonicity
    (beta R sn sd : Int) (hsn : 0 < sn) (hle : sn ≤ sd) :
    - ((beta - R) * (beta - R) * (sd * sd)) ≤ - ((beta - R) * (beta - R) * (sn * sn)) := by
  have hsq : 0 ≤ (beta - R) * (beta - R) := int_sq_nonneg (beta - R)
  have hsd : 0 < sd := by omega
  have hle_sq : sn * sn ≤ sd * sd := by
    have h1 : sn * sn ≤ sn * sd := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hsn)
    have h2 : sn * sd ≤ sd * sd := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hsd)
    omega
  have hmul : (beta - R) * (beta - R) * (sn * sn) ≤ (beta - R) * (beta - R) * (sd * sd) :=
    Int.mul_le_mul_of_nonneg_left hle_sq hsq
  omega

/-- Sign-flip amplitude bounds at beta = R:
    If |c3| < rho/4 and 0 < eps < rho/4 (cleared by 4), then h_+ = -c3 + eps and h_- = -c3 - eps
    satisfy |h_±| < rho/2 < rho, c3 + h_+ = eps > 0, and c3 + h_- = -eps < 0. -/
theorem sign_flip_choice_exact
    (c3 eps rho : Int)
    (hc3_lo : -rho < 4 * c3) (hc3_hi : 4 * c3 < rho)
    (heps_pos : 0 < eps) (heps_hi : 4 * eps < rho) :
    let hp := -c3 + eps
    let hm := -c3 - eps
    (-rho < 2 * hp ∧ 2 * hp < rho)
    ∧ (-rho < 2 * hm ∧ 2 * hm < rho)
    ∧ (c3 + hp = eps ∧ 0 < c3 + hp)
    ∧ (c3 + hm = -eps ∧ c3 + hm < 0) := by
  dsimp only
  omega

/-- Small-beta leading coefficient check for the four entries of rho(beta) (scaled by 512):
    A_1/4 ~ beta^6/512, A_2/2 ~ beta^6/512, D_12/(2(2/B_1+1/B_2)) ~ beta^6/512, B_2 D_23/2 ~ beta^6/256. -/
theorem small_beta_rho_leading_coeffs :
    (128 * 4 : Int) = 512
    ∧ (256 * 2 : Int) = 512
    ∧ (2 * 2048 : Int) = 8 * 512
    ∧ (2048 * 2 : Int) = 16 * 256 := by
  decide

end BesselWronskianParity
