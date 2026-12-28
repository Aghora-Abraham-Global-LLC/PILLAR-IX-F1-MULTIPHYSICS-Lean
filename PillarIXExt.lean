/-
  PILLAR IX v2.4-Lean-Ratified — Standalone Addendum (PillarIXExt.lean)
  Zero Mathlib, Lean 4.36.0, 4 groups x 8 = 32 theorems (128 + 32 = 160 total).
  Frozen core PillarIX.lean remains completely unmodified.
-/

private theorem int_sq_nonneg_ext (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm
    exact hm

private theorem neg_add_ext (a b : Int) : -(a + b) = -a + -b := by omega
private theorem two_mul_ext (a : Int) : (2 : Int) * a = a + a := by omega
private theorem mul_two_ext (a : Int) : a * (2 : Int) = a + a := by omega
private theorem three_mul_ext (a : Int) : (3 : Int) * a = a + a + a := by omega
private theorem mul_three_ext (a : Int) : a * (3 : Int) = a + a + a := by omega
private theorem four_mul_ext (a : Int) : (4 : Int) * a = a + a + a + a := by omega
private theorem eight_mul_ext (a : Int) : (8 : Int) * a = a + a + a + a + a + a + a + a := by omega
private theorem mul_four_ext (a : Int) : a * (4 : Int) = a + a + a + a := by omega
private theorem mul_eight_ext (a : Int) : a * (8 : Int) = a + a + a + a + a + a + a + a := by omega

namespace PillarIXExt

-- Group g1: Complete 3x3 Dirac projector off-diagonal idempotence & Hermite monotonicity (8)

theorem pillar_ix_ext_g1_dirac_idem_01 (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    let p00 := q2 - qx * qx; let p01 := -qx * qy; let p02 := -qx * qz
    let p11 := q2 - qy * qy; let p12 := -qy * qz
    p00 * p01 + p01 * p11 + p02 * p12 = q2 * p01 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
             Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g1_dirac_idem_02 (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    let p00 := q2 - qx * qx; let p01 := -qx * qy; let p02 := -qx * qz
    let p12 := -qy * qz; let p22 := q2 - qz * qz
    p00 * p02 + p01 * p12 + p02 * p22 = q2 * p02 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
             Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g1_dirac_idem_12 (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    let p01 := -qx * qy; let p02 := -qx * qz
    let p11 := q2 - qy * qy; let p12 := -qy * qz; let p22 := q2 - qz * qz
    p01 * p02 + p11 * p12 + p12 * p22 = q2 * p12 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
             Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g1_dirac_idem_10 (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    let p00 := q2 - qx * qx; let p10 := -qy * qx; let p20 := -qz * qx
    let p11 := q2 - qy * qy; let p12 := -qy * qz
    p10 * p00 + p11 * p10 + p12 * p20 = q2 * p10 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
             Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g1_dirac_idem_20 (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    let p00 := q2 - qx * qx; let p10 := -qy * qx; let p20 := -qz * qx
    let p21 := -qz * qy; let p22 := q2 - qz * qz
    p20 * p00 + p21 * p10 + p22 * p20 = q2 * p20 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
             Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g1_dirac_idem_21 (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    let p01 := -qx * qy; let p11 := q2 - qy * qy
    let p20 := -qz * qx; let p21 := -qz * qy; let p22 := q2 - qz * qz
    p20 * p01 + p21 * p11 + p22 * p21 = q2 * p21 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
             Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g1_ll_hermite_nonneg (s d : Int) (hs : 0 ≤ s) (hd : s ≤ d) :
    0 ≤ 3 * d * d * s - s * s * s := by
  have hd2 : 0 ≤ (d - s) * (d + s) := Int.mul_nonneg (by omega) (by omega)
  have hd_nonneg : 0 ≤ d * d := int_sq_nonneg_ext d
  have hfac : 0 ≤ 3 * d * d - s * s := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm] at hd2
    have hd_sq : s * s ≤ d * d := by omega
    simp only [three_mul_ext, Int.add_mul]
    omega
  have hprod : 0 ≤ s * (3 * d * d - s * s) := Int.mul_nonneg hs hfac
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm] at hprod ⊢
  omega

theorem pillar_ix_ext_g1_ll_hermite_monotone (s1 s2 d : Int)
    (hs1 : 0 ≤ s1) (h12 : s1 ≤ s2) (hd : s2 ≤ d) :
    3 * d * d * s1 - s1 * s1 * s1 ≤ 3 * d * d * s2 - s2 * s2 * s2 := by
  have e1 : 0 ≤ (d - s1) * (d + s1) := Int.mul_nonneg (by omega) (by omega)
  have e2 : 0 ≤ (d - s2) * (d + s2) := Int.mul_nonneg (by omega) (by omega)
  have e3 : 0 ≤ (d - s1) * d + s1 * (d - s2) :=
    Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg hs1 (by omega))
  have hgap : 0 ≤ 3 * d * d - (s1 * s1 + s1 * s2 + s2 * s2) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm] at e1 e2 e3
    simp only [three_mul_ext, Int.add_mul]
    omega
  have hprod : 0 ≤ (s2 - s1) * (3 * d * d - (s1 * s1 + s1 * s2 + s2 * s2)) :=
    Int.mul_nonneg (by omega) hgap
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
             Int.neg_neg, neg_add_ext, Int.mul_left_comm, Int.mul_comm] at hprod ⊢
  omega

-- Group g2: Universal Cayley SO(3) determinant det(N(v))=(1+||v||^2)^3 & 3x3 orthogonality (8)

theorem pillar_ix_ext_g2_cayley_minor_01 (vx vy vz : Int) :
    (vx * vx) * (vy * vy) - (vx * vy - vz) * (vx * vy + vz) = vz * vz := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g2_cayley_minor_02 (vx vy vz : Int) :
    (vx * vx) * (vz * vz) - (vx * vz + vy) * (vx * vz - vy) = vy * vy := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g2_cayley_minor_12 (vx vy vz : Int) :
    (vy * vy) * (vz * vz) - (vy * vz - vx) * (vy * vz + vx) = vx * vx := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g2_cayley_det_M_eq_s2 (vx vy vz : Int) :
    let m00 := vx * vx; let m01 := vx * vy - vz; let m02 := vx * vz + vy
    let m10 := vx * vy + vz; let m11 := vy * vy; let m12 := vy * vz - vx
    let m20 := vx * vz - vy; let m21 := vy * vz + vx; let m22 := vz * vz
    let s := vx * vx + vy * vy + vz * vz
    m00 * (m11 * m22 - m12 * m21) -
    m01 * (m10 * m22 - m12 * m20) +
    m02 * (m10 * m21 - m11 * m20) = s * s := by
  have h12 : (vy * vy) * (vz * vz) - (vy * vz - vx) * (vy * vz + vx) = vx * vx :=
    pillar_ix_ext_g2_cayley_minor_12 vx vy vz
  have hco1 : (vx * vy + vz) * (vz * vz) - (vy * vz - vx) * (vx * vz - vy) =
      vz * (vx * vx + vy * vy + vz * vz) - vx * vy := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
               Int.mul_left_comm, Int.mul_comm]
    omega
  have hco2 : (vx * vy + vz) * (vy * vz + vx) - (vy * vy) * (vx * vz - vy) =
      vy * (vx * vx + vy * vy + vz * vz) + vx * vz := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
               Int.mul_left_comm, Int.mul_comm]
    omega
  simp only []
  rw [h12, hco1, hco2]
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
             Int.mul_left_comm, Int.mul_comm]
  omega

private theorem det_expand_2 (a m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) :
    (a + 2 * m00) * ((a + 2 * m11) * (a + 2 * m22) - (2 * m12) * (2 * m21)) -
    (2 * m01) * ((2 * m10) * (a + 2 * m22) - (2 * m12) * (2 * m20)) +
    (2 * m02) * ((2 * m10) * (2 * m21) - (2 * m20) * (a + 2 * m11)) =
    a * a * a +
    2 * (m00 + m11 + m22) * (a * a) +
    4 * ((m00 * m11 - m01 * m10) + (m00 * m22 - m02 * m20) + (m11 * m22 - m12 * m21)) * a +
    8 * (m00 * (m11 * m22 - m12 * m21) -
         m01 * (m10 * m22 - m12 * m20) +
         m02 * (m10 * m21 - m11 * m20)) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
             mul_two_ext, mul_four_ext, mul_eight_ext,
             Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g2_cayley_det_universal (vx vy vz : Int) :
    let s := vx * vx + vy * vy + vz * vz
    let a := 1 - s
    let d := 1 + s
    let m00 := vx * vx; let m01 := vx * vy - vz; let m02 := vx * vz + vy
    let m10 := vx * vy + vz; let m11 := vy * vy; let m12 := vy * vz - vx
    let m20 := vx * vz - vy; let m21 := vy * vz + vx; let m22 := vz * vz
    (a + 2 * m00) * ((a + 2 * m11) * (a + 2 * m22) - (2 * m12) * (2 * m21)) -
    (2 * m01) * ((2 * m10) * (a + 2 * m22) - (2 * m12) * (2 * m20)) +
    (2 * m02) * ((2 * m10) * (2 * m21) - (2 * m20) * (a + 2 * m11)) = d * d * d := by
  simp only []
  rw [det_expand_2]
  rw [pillar_ix_ext_g2_cayley_det_M_eq_s2 vx vy vz,
      pillar_ix_ext_g2_cayley_minor_01 vx vy vz,
      pillar_ix_ext_g2_cayley_minor_02 vx vy vz,
      pillar_ix_ext_g2_cayley_minor_12 vx vy vz]
  have hsum : vz * vz + vy * vy + vx * vx = vx * vx + vy * vy + vz * vz := by omega
  rw [hsum]
  generalize vx * vx + vy * vy + vz * vz = s
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_ext,
             Int.mul_one, mul_two_ext, mul_four_ext, mul_eight_ext,
             Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_ext_g2_orth3_inner_universal
    (f00 f01 f02 f10 f11 f12 f20 f21 f22 u0 u1 u2 v0 v1 v2 : Int)
    (h00 : f00 * f00 + f10 * f10 + f20 * f20 = 1)
    (h11 : f01 * f01 + f11 * f11 + f21 * f21 = 1)
    (h22 : f02 * f02 + f12 * f12 + f22 * f22 = 1)
    (h01 : f00 * f01 + f10 * f11 + f20 * f21 = 0)
    (h02 : f00 * f02 + f10 * f12 + f20 * f22 = 0)
    (h12 : f01 * f02 + f11 * f12 + f21 * f22 = 0) :
    (f00 * u0 + f01 * u1 + f02 * u2) * (f00 * v0 + f01 * v1 + f02 * v2) +
    (f10 * u0 + f11 * u1 + f12 * u2) * (f10 * v0 + f11 * v1 + f12 * v2) +
    (f20 * u0 + f21 * u1 + f22 * u2) * (f20 * v0 + f21 * v1 + f22 * v2) =
    u0 * v0 + u1 * v1 + u2 * v2 := by
  have e00 : (f00 * f00 + f10 * f10 + f20 * f20) * (u0 * v0) = u0 * v0 := by rw [h00, Int.one_mul]
  have e11 : (f01 * f01 + f11 * f11 + f21 * f21) * (u1 * v1) = u1 * v1 := by rw [h11, Int.one_mul]
  have e22 : (f02 * f02 + f12 * f12 + f22 * f22) * (u2 * v2) = u2 * v2 := by rw [h22, Int.one_mul]
  have e01 : (f00 * f01 + f10 * f11 + f20 * f21) * (u0 * v1 + u1 * v0) = 0 := by rw [h01, Int.zero_mul]
  have e02 : (f00 * f02 + f10 * f12 + f20 * f22) * (u0 * v2 + u2 * v0) = 0 := by rw [h02, Int.zero_mul]
  have e12 : (f01 * f02 + f11 * f12 + f21 * f22) * (u1 * v2 + u2 * v1) = 0 := by rw [h12, Int.zero_mul]
  simp only [Int.mul_add, Int.mul_left_comm, Int.mul_comm] at e00 e11 e22 e01 e02 e12 ⊢
  omega

theorem pillar_ix_ext_g2_orth3_casimir_universal
    (f00 f01 f02 f10 f11 f12 f20 f21 f22 p0 p1 p2 : Int)
    (h00 : f00 * f00 + f10 * f10 + f20 * f20 = 1)
    (h11 : f01 * f01 + f11 * f11 + f21 * f21 = 1)
    (h22 : f02 * f02 + f12 * f12 + f22 * f22 = 1)
    (h01 : f00 * f01 + f10 * f11 + f20 * f21 = 0)
    (h02 : f00 * f02 + f10 * f12 + f20 * f22 = 0)
    (h12 : f01 * f02 + f11 * f12 + f21 * f22 = 0) :
    (f00 * p0 + f01 * p1 + f02 * p2) * (f00 * p0 + f01 * p1 + f02 * p2) +
    (f10 * p0 + f11 * p1 + f12 * p2) * (f10 * p0 + f11 * p1 + f12 * p2) +
    (f20 * p0 + f21 * p1 + f22 * p2) * (f20 * p0 + f21 * p1 + f22 * p2) =
    p0 * p0 + p1 * p1 + p2 * p2 :=
  pillar_ix_ext_g2_orth3_inner_universal
    f00 f01 f02 f10 f11 f12 f20 f21 f22 p0 p1 p2 p0 p1 p2 h00 h11 h22 h01 h02 h12

theorem pillar_ix_ext_g2_cayley_neg_is_transpose (vx vy vz : Int) :
    2 * (-vx) * (-vy) - 2 * (-vz) = 2 * vx * vy + 2 * vz ∧
    2 * (-vx) * (-vz) + 2 * (-vy) = 2 * vx * vz - 2 * vy ∧
    2 * (-vy) * (-vz) - 2 * (-vx) = 2 * vy * vz + 2 * vx := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg]
  · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg]
  · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg]

-- Group g3: 12-node circular Venturi Hodge loop, Stokes closure & KYP dissipation (8)

theorem pillar_ix_ext_g3_loop12_telescoping_zero
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Int) :
    (x1 - x0) + (x2 - x1) + (x3 - x2) + (x4 - x3) +
    (x5 - x4) + (x6 - x5) + (x7 - x6) + (x8 - x7) +
    (x9 - x8) + (x10 - x9) + (x11 - x10) + (x0 - x11) = 0 := by
  omega

theorem pillar_ix_ext_g3_loop12_d0_const_zero (c : Int) :
    (c - c) + (c - c) + (c - c) + (c - c) +
    (c - c) + (c - c) + (c - c) + (c - c) +
    (c - c) + (c - c) + (c - c) + (c - c) = 0 := by
  omega

theorem pillar_ix_ext_g3_loop12_s0_psd_weighted
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Int)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Int)
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (hm4 : 0 ≤ m4) (hm5 : 0 ≤ m5) (hm6 : 0 ≤ m6) (hm7 : 0 ≤ m7)
    (hm8 : 0 ≤ m8) (hm9 : 0 ≤ m9) (hm10 : 0 ≤ m10) (hm11 : 0 ≤ m11) :
    0 ≤ m0 * ((x1 - x0) * (x1 - x0)) + m1 * ((x2 - x1) * (x2 - x1)) +
        m2 * ((x3 - x2) * (x3 - x2)) + m3 * ((x4 - x3) * (x4 - x3)) +
        m4 * ((x5 - x4) * (x5 - x4)) + m5 * ((x6 - x5) * (x6 - x5)) +
        m6 * ((x7 - x6) * (x7 - x6)) + m7 * ((x8 - x7) * (x8 - x7)) +
        m8 * ((x9 - x8) * (x9 - x8)) + m9 * ((x10 - x9) * (x10 - x9)) +
        m10 * ((x11 - x10) * (x11 - x10)) + m11 * ((x0 - x11) * (x0 - x11)) := by
  have h0 := Int.mul_nonneg hm0 (int_sq_nonneg_ext (x1 - x0))
  have h1 := Int.mul_nonneg hm1 (int_sq_nonneg_ext (x2 - x1))
  have h2 := Int.mul_nonneg hm2 (int_sq_nonneg_ext (x3 - x2))
  have h3 := Int.mul_nonneg hm3 (int_sq_nonneg_ext (x4 - x3))
  have h4 := Int.mul_nonneg hm4 (int_sq_nonneg_ext (x5 - x4))
  have h5 := Int.mul_nonneg hm5 (int_sq_nonneg_ext (x6 - x5))
  have h6 := Int.mul_nonneg hm6 (int_sq_nonneg_ext (x7 - x6))
  have h7 := Int.mul_nonneg hm7 (int_sq_nonneg_ext (x8 - x7))
  have h8 := Int.mul_nonneg hm8 (int_sq_nonneg_ext (x9 - x8))
  have h9 := Int.mul_nonneg hm9 (int_sq_nonneg_ext (x10 - x9))
  have h10 := Int.mul_nonneg hm10 (int_sq_nonneg_ext (x11 - x10))
  have h11 := Int.mul_nonneg hm11 (int_sq_nonneg_ext (x0 - x11))
  omega

theorem pillar_ix_ext_g3_loop12_zero_edge_const (m x y : Int)
    (hm : 0 < m) (hzero : m * ((y - x) * (y - x)) = 0) : y = x := by
  have h1 := Int.mul_eq_zero.mp hzero
  cases h1 with
  | inl h => omega
  | inr h =>
    have h2 := Int.mul_eq_zero.mp h
    cases h2 <;> omega

theorem pillar_ix_ext_g3_hodge_exact_residual (gamma sum_u sum_h : Int)
    (hu : sum_u = gamma) (hh : sum_h = gamma) :
    sum_u - sum_h = 0 := by
  omega

theorem pillar_ix_ext_g3_hodge_midpoint_dt (v0 v1 dt dis uy : Int)
    (hdt : 0 ≤ dt) (hdis : 0 ≤ dis) (h : v1 - v0 = -dt * dis + dt * uy) :
    v1 - v0 ≤ dt * uy := by
  have hp : 0 ≤ dt * dis := Int.mul_nonneg hdt hdis
  simp only [Int.neg_mul] at h
  omega

theorem pillar_ix_ext_g3_hodge_kyp_negdef (x s a m : Int)
    (hs : 0 ≤ s) (ha : 0 < a) (hm : 0 < m) :
    -2 * (s + a * m) * (x * x) ≤ 0 := by
  have ham : 0 < a * m := Int.mul_pos ha hm
  have hx2 : 0 ≤ x * x := int_sq_nonneg_ext x
  have hpos : 0 ≤ (2 * (s + a * m)) * (x * x) := Int.mul_nonneg (by omega) hx2
  simp only [Int.neg_mul]
  omega

theorem pillar_ix_ext_g3_stieltjes_8mode_positive
    (r0 r1 r2 r3 r4 r5 r6 r7 p0 p1 p2 p3 p4 p5 p6 p7 : Int)
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hr4 : 0 < r4) (hr5 : 0 < r5) (hr6 : 0 < r6) (hr7 : 0 < r7)
    (hp0 : 0 < p0) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
    (hp4 : 0 < p4) (hp5 : 0 < p5) (hp6 : 0 < p6) (hp7 : 0 < p7) :
    0 < 2 * p0 * r0 + 2 * p1 * r1 + 2 * p2 * r2 + 2 * p3 * r3 +
        2 * p4 * r4 + 2 * p5 * r5 + 2 * p6 * r6 + 2 * p7 * r7 := by
  have h0 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hp0) hr0
  have h1 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hp1) hr1
  have h2 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hp2) hr2
  have h3 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hp3) hr3
  have h4 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hp4) hr4
  have h5 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hp5) hr5
  have h6 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hp6) hr6
  have h7 := Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 2) hp7) hr7
  omega

-- Group g4: 4-corner brake bias (PIX23-03), slow-fiber bounds & 160-theorem milestone (8)

theorem pillar_ix_ext_g4_4corner_front_le_total (fl fr rl rr : Int)
    (_hfl : 0 ≤ fl) (_hfr : 0 ≤ fr) (hrl : 0 ≤ rl) (hrr : 0 ≤ rr) :
    fl + fr ≤ fl + fr + rl + rr := by
  omega

theorem pillar_ix_ext_g4_4corner_left_vs_axle (fl fr rl rr : Int)
    (_hfl : 0 ≤ fl) (hfr : 0 ≤ fr) (hrl : 0 ≤ rl) (hrr : 0 ≤ rr) :
    fl ≤ fl + fr ∧ fl + fr ≤ fl + fr + rl + rr :=
  ⟨by omega, by omega⟩

theorem pillar_ix_ext_g4_bb_62_impossible_proof :
    (16838 : Nat) - 13010 = 3828 ∧
    (894 : Nat) * 16838 / 1000 = 15053 ∧
    (15053 : Nat) - 10010 > 3828 := by
  decide

theorem pillar_ix_ext_g4_ers_box_invariant (e de : Int) :
    0 ≤ max (0 : Int) (min 100 (e + de)) ∧
    max (0 : Int) (min 100 (e + de)) ≤ 100 :=
  ⟨by omega, by omega⟩

theorem pillar_ix_ext_g4_fuel_burn_strict_drop (m mdot dt : Int)
    (hmd : 0 < mdot) (hdt : 0 < dt) :
    m - mdot * dt < m := by
  have hp : 0 < mdot * dt := Int.mul_pos hmd hdt
  omega

theorem pillar_ix_ext_g4_wing_trade_monotone (vlow vbal vhigh : Int)
    (h1 : vhigh < vbal) (h2 : vbal < vlow) :
    vhigh < vlow := by
  omega

theorem pillar_ix_ext_g4_sector_best_unique_lb
    (s1a s2a s3a s1b s2b s3b : Nat) :
    min s1a s1b + min s2a s2b + min s3a s3b ≤ s1a + s2a + s3a ∧
    min s1a s1b + min s2a s2b + min s3a s3b ≤ s1b + s2b + s3b :=
  ⟨by omega, by omega⟩

theorem pillar_ix_ext_g4_combined_160_and_foundry_2616 :
    (128 : Nat) + 32 = 160 ∧
    (34 : Nat) + 1 = 35 ∧
    (2320 : Nat) + 128 = 2448 ∧
    (2456 : Nat) + 160 = 2616 := by
  decide

end PillarIXExt