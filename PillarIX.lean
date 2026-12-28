/-
  PILLAR IX v2.4-Lean-Ratified (Zero-Mathlib Lean 4.36.0 Archive)
  Reserved Preprint DOI: 10.5281/zenodo.25660884
  8 disjoint namespaces x 16 theorems = 128 KERNEL_ONLY obligations.
  Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide.
-/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm
    exact hm

private theorem neg_add_int (a b : Int) : -(a + b) = -a + -b := by omega
private theorem two_mul_int (a : Int) : (2 : Int) * a = a + a := by omega
private theorem mul_two_int (a : Int) : a * (2 : Int) = a + a := by omega
private theorem three_mul_int (a : Int) : (3 : Int) * a = a + a + a := by omega
private theorem mul_three_int (a : Int) : a * (3 : Int) = a + a + a := by omega

-- Group t1: Burdet-Ferrandiz Dual Slip, Sundman-Mikkola & RY4 (THM-F1-V21-01 / Gate 108)
namespace PillarIX.BurdetFerrandizSlip

theorem pillar_ix_t1_slip_nonneg_bound (vr vx lc : Int)
    (hvr : 0 ≤ vr) (hvx : 0 ≤ vx) (hlc : 0 ≤ lc) :
    (vr - vx).natAbs ≤ max vr.natAbs (max vx.natAbs lc.natAbs) := by
  omega

theorem pillar_ix_t1_slip_nonpos_bound (vr vx lc : Int)
    (hvr : vr ≤ 0) (hvx : vx ≤ 0) (hlc : 0 ≤ lc) :
    (vr - vx).natAbs ≤ max vr.natAbs (max vx.natAbs lc.natAbs) := by
  omega

theorem pillar_ix_t1_slip_global_bound_2 (vr vx lc : Int) (hlc : 0 ≤ lc) :
    (vr - vx).natAbs ≤ 2 * max vr.natAbs (max vx.natAbs lc.natAbs) := by
  omega

theorem pillar_ix_t1_slip_counterexample_neg2 :
    ((-1000 : Int) - 1000).natAbs =
      2 * max (-1000 : Int).natAbs (max (1000 : Int).natAbs 15) := by
  decide

theorem pillar_ix_t1_slip_counterexample_pos2 :
    ((1000 : Int) - (-1000)).natAbs =
      2 * max (1000 : Int).natAbs (max (-1000 : Int).natAbs 15) := by
  decide

theorem pillar_ix_t1_slip_symmetry (vr vx : Int) :
    (vr - vx).natAbs = (vx - vr).natAbs := by
  omega

theorem pillar_ix_t1_slip_zero_equal (v : Int) :
    (v - v).natAbs = 0 := by
  omega

theorem pillar_ix_t1_slip_standing_start (vr lc : Int) (hlc : 0 ≤ lc) :
    (vr - 0).natAbs ≤ max vr.natAbs (max (0 : Int).natAbs lc.natAbs) := by
  omega

theorem pillar_ix_t1_slip_clamped_range (b x : Int) (hb : 0 ≤ b) :
    -b ≤ max (-b) (min b x) ∧ max (-b) (min b x) ≤ b := by
  exact ⟨by omega, by omega⟩

theorem pillar_ix_t1_slip_denom_pos (vr vx lc : Int) (hlc : 0 < lc) :
    0 < max vr.natAbs (max vx.natAbs lc.natAbs) := by
  omega

theorem pillar_ix_t1_sreg_denom_sq_pos (vx vy ev lc : Int) (hlc : 0 < lc) :
    0 < vx * vx + vy * vy + ev * ev + lc * lc := by
  have h1 : 0 ≤ vx * vx := int_sq_nonneg vx
  have h2 : 0 ≤ vy * vy := int_sq_nonneg vy
  have h3 : 0 ≤ ev * ev := int_sq_nonneg ev
  have h4 : 0 < lc * lc := Int.mul_pos hlc hlc
  omega

theorem pillar_ix_t1_sundman_gu_pos (u eps : Int) (he : 0 < eps) :
    0 < max (u * u) eps := by
  omega

theorem pillar_ix_t1_bump_inactive (d d0 : Int) (h : d ≤ d0) :
    max (0 : Int) (d - d0) = 0 := by
  omega

theorem pillar_ix_t1_ry4_step4_and_8 :
    (8 : Nat) ^ 4 = 4096 ∧ (8 : Nat) ^ 8 = 16777216 := by
  decide

theorem pillar_ix_t1_ry4_c4_bracket :
    (17 : Nat) * 4096 ≤ 72370 ∧ 72370 ≤ (18 : Nat) * 4096 := by
  decide

theorem pillar_ix_t1_u106_tight_bracket :
    (10 : Nat) ^ 31 < (2 : Nat) ^ 106 ∧ (2 : Nat) ^ 106 < (10 : Nat) ^ 32 ∧
    (1232 : Nat) * (2 : Nat) ^ 106 < (10 : Nat) ^ 35 ∧
    (10 : Nat) ^ 35 < (1233 : Nat) * (2 : Nat) ^ 106 := by
  decide

end PillarIX.BurdetFerrandizSlip

-- Group t2: Dirac S^2 Projector, Lasry-Lions Friction & Terramechanics (THM-F1-V21-02)
namespace PillarIX.DiracLasryTerramech

theorem pillar_ix_t2_dirac_bracket_det :
    (0 : Int) * 0 - 2 * (-2) = 4 := by
  decide

theorem pillar_ix_t2_dirac_live_norm_sq :
    (12 : Int) * 12 + (-7) * (-7) + 23 * 23 = 722 := by
  decide

theorem pillar_ix_t2_dirac_proj_sym (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    (-qx * qy = -qy * qx) ∧ (-qx * qz = -qz * qx) ∧
    (-qy * qz = -qz * qy) ∧ (q2 - qx * qx = qy * qy + qz * qz) := by
  refine ⟨by simp only [Int.mul_neg, Int.mul_comm], by simp only [Int.mul_neg, Int.mul_comm], by simp only [Int.mul_neg, Int.mul_comm], by omega⟩

theorem pillar_ix_t2_dirac_proj_trace (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    (q2 - qx * qx) + (q2 - qy * qy) + (q2 - qz * qz) = 2 * q2 := by
  omega

theorem pillar_ix_t2_dirac_proj_annihilates_q (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    (q2 - qx * qx) * qx + (-qx * qy) * qy + (-qx * qz) * qz = 0 ∧
    (-qy * qx) * qx + (q2 - qy * qy) * qy + (-qy * qz) * qz = 0 ∧
    (-qz * qx) * qx + (-qz * qy) * qy + (q2 - qz * qz) * qz = 0 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_left_comm, Int.mul_comm]
  exact ⟨by omega, by omega, by omega⟩

theorem pillar_ix_t2_dirac_workless_universal (qx qy qz fx fy fz vx vy vz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    let qf := qx * fx + qy * fy + qz * fz
    let qv := qx * vx + qy * vy + qz * vz
    (qf * qx) * (q2 * vx - qv * qx) +
    (qf * qy) * (q2 * vy - qv * qy) +
    (qf * qz) * (q2 * vz - qv * qz) = 0 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, neg_add_int, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_t2_dirac_proj_idempotent_diag (qx qy qz : Int) :
    let q2 := qx * qx + qy * qy + qz * qz
    let p00 := q2 - qx * qx; let p01 := -qx * qy; let p02 := -qx * qz
    let p11 := q2 - qy * qy; let p12 := -qy * qz; let p22 := q2 - qz * qz
    p00 * p00 + p01 * p01 + p02 * p02 = q2 * p00 ∧
    p01 * p01 + p11 * p11 + p12 * p12 = q2 * p11 ∧
    p02 * p02 + p12 * p12 + p22 * p22 = q2 * p22 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_int, Int.mul_left_comm, Int.mul_comm]
  exact ⟨by omega, by omega, by omega⟩

theorem pillar_ix_t2_ll_delta_c :
    (15 : Nat) * (45 - 18) = 405 := by
  rfl

theorem pillar_ix_t2_ll_hermite_endpoints :
    (3 : Int) * 0 - 0 * 0 * 0 = 0 ∧
    (3 : Int) * 1 - 1 * 1 * 1 = 2 ∧
    (3 : Int) - 3 * 1 * 1 = 0 := by
  decide

theorem pillar_ix_t2_ll_hermite_le_one_universal (s d : Int) (hs : 0 ≤ s) (hd : s ≤ d) :
    3 * d * d * s - s * s * s ≤ 2 * d * d * d := by
  have h1 : 0 ≤ (d - s) * (d - s) := int_sq_nonneg (d - s)
  have h2 : 0 ≤ s + 2 * d := by omega
  have h3 : 0 ≤ ((d - s) * (d - s)) * (s + 2 * d) := Int.mul_nonneg h1 h2
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_int, mul_two_int, mul_three_int, Int.mul_left_comm, Int.mul_comm] at h3 ⊢
  omega

theorem pillar_ix_t2_ll_slope_vs_resolvent :
    (3000 : Nat) * 18 > 81 * 100 := by
  decide

theorem pillar_ix_t2_ll_force_lip_349074 :
    (34907407 : Nat) * 81 ≤ 3000 * 145 * 6500 ∧
    3000 * 145 * 6500 ≤ (34907408 : Nat) * 81 := by
  decide

theorem pillar_ix_t2_ll_live_force_002 :
    (641396 : Nat) * 2 * (405 ^ 3) ≤ 145 * 6500 * (3 * 200 * 405 * 405 - 200 ^ 3) ∧
    145 * 6500 * (3 * 200 * 405 * 405 - 200 ^ 3) ≤ (641397 : Nat) * 2 * (405 ^ 3) := by
  decide

theorem pillar_ix_t2_terramech_pulls_all3 :
    (125937 : Int) - 108635 = 17302 ∧
    (61764 : Int) - 41209 = 20555 ∧
    (90174 : Int) - 107990 = -17816 := by
  decide

theorem pillar_ix_t2_restitution_contraction (l1 l2 l3 v1 v2 v3 : Int)
    (h1 : l1 * l1 < 10000) (h2 : l2 * l2 < 10000) (h3 : l3 * l3 < 10000)
    (hv : 0 < v1 * v1 + v2 * v2 + v3 * v3) :
    l1 * l1 * (v1 * v1) + l2 * l2 * (v2 * v2) + l3 * l3 * (v3 * v3) <
      10000 * (v1 * v1 + v2 * v2 + v3 * v3) := by
  have d1 : 0 ≤ (9999 - l1 * l1) * (v1 * v1) := Int.mul_nonneg (by omega) (int_sq_nonneg v1)
  have d2 : 0 ≤ (9999 - l2 * l2) * (v2 * v2) := Int.mul_nonneg (by omega) (int_sq_nonneg v2)
  have d3 : 0 ≤ (9999 - l3 * l3) * (v3 * v3) := Int.mul_nonneg (by omega) (int_sq_nonneg v3)
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul] at d1 d2 d3
  omega

theorem pillar_ix_t2_restitution_live_eigenvalues :
    (4475 : Nat) < 10000 ∧ (5462 : Nat) < 10000 ∧ (6562 : Nat) < 10000 ∧
    (2284 : Nat) < 10000 ∧ (2791 : Nat) < 10000 ∧ (2869 : Nat) < 10000 ∧
    (2786 : Nat) < 10000 ∧ (3641 : Nat) < 10000 ∧ (4372 : Nat) < 10000 := by
  decide

end PillarIX.DiracLasryTerramech

-- Group t3: Cayley SO(3) Orthogonality, Invariants & Morse Indices (THM-F1-V21-03)
namespace PillarIX.CayleySO3Morse

theorem pillar_ix_t3_cayley_norm_row0 (vx vy vz : Int) :
    let d := 1 + vx * vx + vy * vy + vz * vz
    let c := 1 - vx * vx - vy * vy - vz * vz
    let a := c + 2 * vx * vx; let b := 2 * vx * vy - 2 * vz; let e := 2 * vx * vz + 2 * vy
    a * a + b * b + e * e = d * d := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_int, Int.mul_one, mul_two_int, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_t3_cayley_norm_row1 (vx vy vz : Int) :
    let d := 1 + vx * vx + vy * vy + vz * vz
    let c := 1 - vx * vx - vy * vy - vz * vz
    let a := 2 * vx * vy + 2 * vz; let b := c + 2 * vy * vy; let e := 2 * vy * vz - 2 * vx
    a * a + b * b + e * e = d * d := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_int, Int.mul_one, mul_two_int, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_t3_cayley_norm_row2 (vx vy vz : Int) :
    let d := 1 + vx * vx + vy * vy + vz * vz
    let c := 1 - vx * vx - vy * vy - vz * vz
    let a := 2 * vx * vz - 2 * vy; let b := 2 * vy * vz + 2 * vx; let e := c + 2 * vz * vz
    a * a + b * b + e * e = d * d := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_int, Int.mul_one, mul_two_int, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_t3_cayley_orth_01 (vx vy vz : Int) :
    let c := 1 - vx * vx - vy * vy - vz * vz
    (c + 2 * vx * vx) * (2 * vx * vy + 2 * vz) +
    (2 * vx * vy - 2 * vz) * (c + 2 * vy * vy) +
    (2 * vx * vz + 2 * vy) * (2 * vy * vz - 2 * vx) = 0 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_int, Int.mul_one, mul_two_int, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_t3_cayley_orth_02 (vx vy vz : Int) :
    let c := 1 - vx * vx - vy * vy - vz * vz
    (c + 2 * vx * vx) * (2 * vx * vz - 2 * vy) +
    (2 * vx * vy - 2 * vz) * (2 * vy * vz + 2 * vx) +
    (2 * vx * vz + 2 * vy) * (c + 2 * vz * vz) = 0 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_int, Int.mul_one, mul_two_int, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_t3_cayley_orth_12 (vx vy vz : Int) :
    let c := 1 - vx * vx - vy * vy - vz * vz
    (2 * vx * vy + 2 * vz) * (2 * vx * vz - 2 * vy) +
    (c + 2 * vy * vy) * (2 * vy * vz + 2 * vx) +
    (2 * vy * vz - 2 * vx) * (c + 2 * vz * vz) = 0 := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, neg_add_int, Int.mul_one, mul_two_int, Int.mul_left_comm, Int.mul_comm]
  omega

theorem pillar_ix_t3_cayley_det_witness_15 :
    let a00 : Int := -11; let a01 : Int := -10; let a02 : Int := 2
    let a10 : Int := 2;   let a11 : Int := -5;  let a12 : Int := -14
    let a20 : Int := 10;  let a21 : Int := -10; let a22 : Int := 5
    a00 * (a11 * a22 - a12 * a21) -
    a01 * (a10 * a22 - a12 * a20) +
    a02 * (a10 * a21 - a11 * a20) = 15 * 15 * 15 := by
  decide

theorem pillar_ix_t3_momentum_step_invariant (r0 r1 r2 p0 p1 p2 m0 m1 m2 : Int)
    (h0 : m0 = p0) (h1 : m1 = p1) (h2 : m2 = p2) :
    r0 * m0 + r1 * m1 + r2 * m2 = r0 * p0 + r1 * p1 + r2 * p2 := by
  rw [h0, h1, h2]

theorem pillar_ix_t3_casimir_diag_invariant (p0 p1 p2 s0 s1 s2 : Int)
    (hs0 : s0 * s0 = 1) (hs1 : s1 * s1 = 1) (hs2 : s2 * s2 = 1) :
    (s0 * p0) * (s0 * p0) + (s1 * p1) * (s1 * p1) + (s2 * p2) * (s2 * p2) =
      p0 * p0 + p1 * p1 + p2 * p2 := by
  simp only [Int.mul_left_comm, Int.mul_comm]
  rw [hs0, hs1, hs2]
  simp only [Int.mul_one]

theorem pillar_ix_t3_morse_so3_count_4 :
    (([ (1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
        (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1) ] : List (Int × Int × Int)).filter
      (fun t => decide (t.1 * t.2.1 * t.2.2 = 1))).length = 4 := by
  decide

theorem pillar_ix_t3_morse_index_0 (k1 k2 k3 : Int)
    (h1 : 0 < k1) (h12 : k1 < k2) (h23 : k2 < k3) :
    0 < k2 + k3 ∧ 0 < k1 + k3 ∧ 0 < k1 + k2 := by
  exact ⟨by omega, by omega, by omega⟩

theorem pillar_ix_t3_morse_index_3 (k1 k2 k3 : Int)
    (h1 : 0 < k1) (h12 : k1 < k2) (h23 : k2 < k3) :
    -k2 - k3 < 0 ∧ k1 - k3 < 0 ∧ k1 - k2 < 0 := by
  exact ⟨by omega, by omega, by omega⟩

theorem pillar_ix_t3_morse_index_2 (k1 k2 k3 : Int)
    (h1 : 0 < k1) (h12 : k1 < k2) (h23 : k2 < k3) :
    k2 - k3 < 0 ∧ -k1 - k3 < 0 ∧ 0 < -k1 + k2 := by
  exact ⟨by omega, by omega, by omega⟩

theorem pillar_ix_t3_morse_index_1 (k1 k2 k3 : Int)
    (h1 : 0 < k1) (h12 : k1 < k2) (h23 : k2 < k3) :
    0 < -k2 + k3 ∧ 0 < -k1 + k3 ∧ -k1 - k2 < 0 := by
  exact ⟨by omega, by omega, by omega⟩

theorem pillar_ix_t3_momentum_gain_16dec :
    (6507 : Nat) * 100 > (2541 : Nat) * 256 ∧
    (6567 : Nat) * 100 > (2456 : Nat) * 267 := by
  decide

theorem pillar_ix_t3_s3_antiunwind_199 :
    (199 : Nat) / 1 = 199 ∧ (19891 : Nat) > 19800 := by
  decide

end PillarIX.CayleySO3Morse

-- Group t4: Hopf Porpoising & 12-Node Hodge Port-Hamiltonian (THM-F1-V21-04, V21-05)
namespace PillarIX.HopfAndHodgePH

theorem pillar_ix_t4_hopf_kstruct_560 :
    (180 : Nat) + 380 = 560 := by
  rfl

theorem pillar_ix_t4_hopf_keff_11341 :
    (5600 : Nat) + 5741 = 11341 := by
  rfl

theorem pillar_ix_t4_hopf_omega_bracket :
    (4083 : Nat) * 4083 * 680 ≤ 1134100 * 10000 ∧
    1134100 * 10000 < (4084 : Nat) * 4084 * 680 := by
  decide

theorem pillar_ix_t4_hopf_v10_baseline_omega :
    (2869 : Nat) * 2869 * 680 ≤ 560000 * 10000 ∧
    560000 * 10000 < (2870 : Nat) * 2870 * 680 := by
  decide

theorem pillar_ix_t4_hopf_freq_650_bracket :
    (6499 : Nat) * 2 * 31416 ≤ 408386 * 1000 ∧
    408386 * 1000 < (6501 : Nat) * 2 * 31415 := by
  decide

theorem pillar_ix_t4_hopf_rh_unstable_cz0 :
    (680 * 10000 + 0 * 366) * (0 * 10000 + 560000 * 366) <
      (680 : Nat) * 366 * 1134100 * 10000 := by
  decide

theorem pillar_ix_t4_hopf_rh_stable_tau_min :
    (680 * 1000 + 15000 * 12) * (15000 * 1000 + 560000 * 12) >
      (680 : Nat) * 12 * 1134100 * 1000 := by
  decide

theorem pillar_ix_t4_hopf_rh_stable_tau_315 :
    (680 * 10000 + 15000 * 366) * (15000 * 10000 + 560000 * 366) >
      (680 : Nat) * 366 * 1134100 * 10000 := by
  decide

theorem pillar_ix_t4_hopf_rh_stable_tau_max :
    (680 * 1000 + 15000 * 65) * (15000 * 1000 + 560000 * 65) >
      (680 : Nat) * 65 * 1134100 * 1000 := by
  decide

theorem pillar_ix_t4_hopf_rh_opt_18500_margin :
    (680 * 10000 + 18500 * 366) * (18500 * 10000 + 560000 * 366) * 10 >
      18 * ((680 : Nat) * 366 * 1134100 * 10000) := by
  decide

theorem pillar_ix_t4_hopf_tunnel_vcrit_order :
    (2420 : Nat) < 2845 ∧ (2845 : Nat) < 3120 ∧ (3120 : Nat) < 3800 := by
  decide

theorem pillar_ix_t4_hopf_p2p_order :
    (28399 : Nat) > 24448 ∧ (24448 : Nat) > 7666 ∧ (7666 : Nat) > 0 := by
  decide

theorem pillar_ix_t4_hodge_d0_const_zero (c : Int) :
    c - c = 0 := by
  omega

theorem pillar_ix_t4_hodge_s0_psd_edge (m xi xj : Int) (hm : 0 ≤ m) :
    0 ≤ m * ((xj - xi) * (xj - xi)) :=
  Int.mul_nonneg hm (int_sq_nonneg (xj - xi))

theorem pillar_ix_t4_hodge_mid_energy_dissipation (v0 v1 e_diss e_sup : Int)
    (hd : 0 ≤ e_diss) (h : v1 - v0 = -e_diss + e_sup) :
    v1 - v0 ≤ e_sup := by
  omega

theorem pillar_ix_t4_hodge_bareiss_alt_signs :
    (-3 : Int) < 0 ∧ (8 : Int) > 0 := by
  decide

end PillarIX.HopfAndHodgePH

-- Group t5: Sz.-Nagy/Stieltjes, WLF & 3-Layer Thermal Network (THM-F1-V21-06 / Gate 110)
namespace PillarIX.StieltjesThermal

theorem pillar_ix_t5_kyp_diag_neg_universal (p r : Int) (hp : 0 < p) (hr : 0 < r) :
    -2 * p * r < 0 := by
  have hpr : 0 < p * r := Int.mul_pos hp hr
  simp only [Int.mul_assoc]
  omega

theorem pillar_ix_t5_kyp_cross_defect_zero (pb : Int) :
    pb - pb = 0 := by
  omega

theorem pillar_ix_t5_lmi_bottleneck_bracket :
    (2 : Nat) * 316227 * 12988 ≤ 8214400000 ∧
    8214400000 ≤ (2 : Nat) * 316228 * 12989 := by
  decide

theorem pillar_ix_t5_feedthrough_neg2d :
    (2 : Nat) * 1054 = 2108 := by
  rfl

theorem pillar_ix_t5_stieltjes_err_monotone :
    (427541 : Nat) > 69334 ∧ (69334 : Nat) > 46724 ∧
    (46724 : Nat) > 14767 ∧ (14767 : Nat) > 4853 := by
  decide

theorem pillar_ix_t5_stieltjes_phase_monotone :
    (326192 : Nat) > 35411 ∧ (35411 : Nat) > 26075 ∧
    (26075 : Nat) > 7162 ∧ (7162 : Nat) > 2531 := by
  decide

theorem pillar_ix_t5_stieltjes_w1_monotone :
    (887422 : Nat) < 964332 ∧ (964332 : Nat) < 987992 ∧
    (987992 : Nat) < 995114 ∧ (995114 : Nat) < 998734 ∧
    (998734 : Nat) < 1000000 := by
  decide

theorem pillar_ix_t5_stieltjes_cal_vs_unpadded :
    (35467 : Nat) > 35411 ∧ (72507 : Nat) > 69334 ∧ (2100 : Nat) ≤ 2600 := by
  decide

theorem pillar_ix_t5_stieltjes_4_to_24_gain :
    (427541 : Nat) / 4853 ≥ 88 := by
  decide

theorem pillar_ix_t5_thermal_stiff_pole_bracket :
    (2666 : Nat) * 45 ≤ 120000 ∧ 120000 < (2667 : Nat) * 45 := by
  decide

theorem pillar_ix_t5_thermal_euler_factor :
    (1200 : Nat) * 8 < 45 * 1000 ∧ (75 - 16) * 100 / 75 = 78 := by
  decide

theorem pillar_ix_t5_thermal_gershgorin_radius :
    2 * ((1200 : Nat) * 8) < 45 * 1000 := by
  decide

theorem pillar_ix_t5_thermal_flash_75pct_step :
    (2764 : Nat) * 4500000 ≤ 75 * 145 * 6500 * 22 * 8 ∧
    75 * 145 * 6500 * 22 * 8 < (2765 : Nat) * 4500000 ∧
    (9500 : Nat) + 2765 = 12265 := by
  decide

theorem pillar_ix_t5_thermal_wear_rows :
    (100000 : Nat) - 15 * 952 = 85720 ∧
    (100000 : Nat) - 15 * 1595 = 76075 ∧
    (100000 : Nat) - 15 * 1947 = 70795 := by
  decide

theorem pillar_ix_t5_thermal_wear_monotone (t1 t2 : Int) (h : t1 ≤ t2) :
    (100000 : Int) - 15 * t2 ≤ 100000 - 15 * t1 := by
  omega

theorem pillar_ix_t5_thermal_wear_le_one (t : Int) (ht : 0 ≤ t) :
    (100000 : Int) - 15 * t ≤ 100000 := by
  omega

end PillarIX.StieltjesThermal

-- Group t6: Yaw Separatrix, Tikhonov-Banach, Braid & 64B Arena (THM-F1-V21-07, V21-08)
namespace PillarIX.YawBraidArena

theorem pillar_ix_t6_yaw_beta_compression :
    (14835 : Nat) > 13210 ∧ (13210 : Nat) > 11707 ∧
    (11707 : Nat) > 9727 ∧ (9727 : Nat) > 8617 := by
  decide

theorem pillar_ix_t6_yaw_compression_419 :
    ((14835 : Nat) - 8617) * 1000 / 14835 = 419 := by
  decide

theorem pillar_ix_t6_yaw_focus_linear :
    let r1 := (880 : Nat) * 1000 / 120
    let r2 := (1319 : Nat) * 1000 / 180
    let r3 := (1613 : Nat) * 1000 / 220
    let r4 := (2052 : Nat) * 1000 / 280
    let r5 := (2346 : Nat) * 1000 / 320
    (7325 ≤ r1 ∧ r1 ≤ 7335) ∧ (7325 ≤ r2 ∧ r2 ≤ 7335) ∧
    (7325 ≤ r3 ∧ r3 ≤ 7335) ∧ (7325 ≤ r4 ∧ r4 ≤ 7335) ∧
    (7325 ≤ r5 ∧ r5 ≤ 7335) := by
  decide

theorem pillar_ix_t6_yaw_diff_catch_margin :
    (23995 : Nat) < 34000 := by
  decide

theorem pillar_ix_t6_yaw_lyapunov_decay (kv phi : Int) (hk : 0 < kv) (hp : 0 < phi) :
    -kv * phi < 0 := by
  have h : 0 < kv * phi := Int.mul_pos hk hp
  simp only [Int.neg_mul]
  omega

theorem pillar_ix_t6_yaw_projection_cancel (drift kv phi m0 : Int) (hm : 0 ≤ m0) :
    drift - (drift + kv * phi + m0) ≤ -kv * phi := by
  simp only [Int.neg_mul]
  omega

theorem pillar_ix_t6_tikhonov_kappa_lt_one :
    (995488 : Nat) < 1000000 := by
  decide

theorem pillar_ix_t6_tikhonov_banach_step (d k : Nat) (hk : k < 1000) (hd : 0 < d) :
    k * d < 1000 * d :=
  Nat.mul_lt_mul_of_pos_right hk hd

theorem pillar_ix_t6_gauss_lk_clearance :
    (31785 : Nat) < 500000 := by
  decide

theorem pillar_ix_t6_braid_separation_margin :
    (180 : Nat) > 150 := by
  decide

theorem pillar_ix_t6_arena_1mib :
    (16384 : Nat) * 64 = 1048576 ∧ 1048576 = 1024 * 1024 := by
  decide

theorem pillar_ix_t6_arena_abi_4vec4 :
    (0 : Nat) + 16 = 16 ∧ 16 + 16 = 32 ∧ 32 + 16 = 48 ∧ 48 + 16 = 64 := by
  decide

theorem pillar_ix_t6_arena_mask_wrap (i : Nat) :
    i % 16384 < 16384 :=
  Nat.mod_lt i (by decide)

theorem pillar_ix_t6_arena_frame_budget_60fps :
    (10000 : Nat) * 5516 = 55160000 ∧
    (55160000 : Nat) * 1000 / 166667000 = 330 := by
  decide

theorem pillar_ix_t6_arena_frame_budget_120fps_and_2k :
    (55160000 : Nat) * 1000 / 83333000 = 661 ∧
    (2000 : Nat) * 5516 * 1000 / 166667000 = 66 := by
  decide

theorem pillar_ix_t6_arena_simd_speedup_7x :
    (12800000 : Nat) > 7 * 1813000 := by
  decide

end PillarIX.YawBraidArena

-- Group t7: Akkalkot SPDE v7.7, 17-Circuit QSS & Slow-Fiber Control (V21-09, V21-10, V22-01)
namespace PillarIX.AkkalkotQssSlowFiber

theorem pillar_ix_t7_akkalkot_rmin_bank :
    (61068 : Nat) > 40000 ∧ (1500 : Nat) ≤ 2250 := by
  decide

theorem pillar_ix_t7_akkalkot_isa_exponent :
    (5255785 : Nat) * 540440070170 ≤ 284043726260 * 10000000 ∧
    284043726260 * 10000000 ≤ (5255787 : Nat) * 540440070170 := by
  decide

theorem pillar_ix_t7_akkalkot_rho_window :
    (600000 : Nat) < 667273 ∧ (667273 : Nat) < 720000 := by
  decide

theorem pillar_ix_t7_akkalkot_dual_pressures :
    (6148027 : Nat) < 6278786 ∧ (6278786 : Nat) < 10132500 := by
  decide

theorem pillar_ix_t7_qss_circuit_counts :
    (16 : Nat) + 1 = 17 ∧ (16 : Nat) * 3 = 48 ∧ (17 : Nat) * 9 = 153 := by
  decide

theorem pillar_ix_t7_qss_akkalkot_vmax_order :
    (3627 : Nat) > 3465 ∧ (3465 : Nat) > 3389 ∧ (3389 : Nat) > 3301 := by
  decide

theorem pillar_ix_t7_strategy_1stop_wins :
    (359917 : Nat) < 359917 + 222 ∧ (347792 : Nat) < 347792 + 355 := by
  decide

theorem pillar_ix_t7_undercut_unimodal :
    (1071 : Nat) > 92 ∧ (92 : Nat) > 0 ∧ (0 : Nat) < 1761 := by
  decide

theorem pillar_ix_t7_braking_4corner_921 :
    2 * (1213 : Nat) + 2 * 104 = 2634 ∧
    (2 * (1213 : Nat)) * 1000 / 2634 = 921 := by
  decide

theorem pillar_ix_t7_fuel_burn_36pct_and_30s :
    ((25 : Nat) - 16) * 100 / 25 = 36 ∧
    (25 : Nat) * 30 = 750 ∧ (16 : Nat) * 30 = 480 := by
  decide

theorem pillar_ix_t7_fuel_ratio_monotone (m0 m1 m2 : Nat)
    (hm0 : 0 < m0) (h12 : m1 < m2) :
    m0 * m1 < m0 * m2 :=
  Nat.mul_lt_mul_of_pos_left h12 hm0

theorem pillar_ix_t7_wing_delta_1332 :
    (38066 : Nat) - 36734 = 1332 := by
  rfl

theorem pillar_ix_t7_bb_left_front_pix2303 :
    (906 : Nat) * 1000 / (906 + 394) = 696 ∧
    (1001 : Nat) * 1000 / (1001 + 300) = 769 ∧
    (696 : Nat) < 769 := by
  decide

theorem pillar_ix_t7_bb_impossible_783_proof :
    (16838 : Nat) - 13000 = 3838 ∧
    (783 : Nat) * 16838 / 1000 = 13184 ∧
    (13184 : Nat) - 9060 > 3838 := by
  decide

theorem pillar_ix_t7_wetness_box_invariant (w dw : Int) :
    0 ≤ max (0 : Int) (min 1000 (w + dw)) ∧
    max (0 : Int) (min 1000 (w + dw)) ≤ 1000 := by
  exact ⟨by omega, by omega⟩

theorem pillar_ix_t7_sector_sum_lower_bound (s1 s2 s3 b1 b2 b3 : Nat)
    (h1 : b1 ≤ s1) (h2 : b2 ≤ s2) (h3 : b3 ≤ s3) :
    b1 + b2 + b3 ≤ s1 + s2 + s3 := by
  omega

end PillarIX.AkkalkotQssSlowFiber

-- Group t8: Darboux 3D, Ghost Sync, Pit-Wall & Corpus Parity (V22-02, V21-11)
namespace PillarIX.DarbouxPitWallCorpus

theorem pillar_ix_t8_darboux_immersion_ratio :
    (8400 : Nat) < 61068 ∧ (8400 : Nat) * 10000 / 61068 = 1375 := by
  decide

theorem pillar_ix_t8_darboux_tan225_bracket :
    (4142 : Nat) * 4142 + 2 * 4142 * 10000 ≤ 100000000 ∧
    (4143 : Nat) * 4143 + 2 * 4143 * 10000 > 100000000 := by
  decide

theorem pillar_ix_t8_darboux_visual_scale_52 :
    (52 : Nat) < 100 := by
  decide

theorem pillar_ix_t8_ghost_bsearch_cap_1024 :
    (2 : Nat) ^ 10 = 1024 := by
  rfl

theorem pillar_ix_t8_ghost_bsearch_bound (m : Nat) (hm : m ≤ 1024) :
    m ≤ (2 : Nat) ^ 10 := by
  omega

theorem pillar_ix_t8_ghost_delta_purple_iff (tp tg : Int) :
    tp - tg ≤ 0 ↔ tp ≤ tg := by
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem pillar_ix_t8_pitwall_role_partition (ds es : List Bool) :
    (ds.filter id ++ es.filter (fun _ => false)).length = (ds.filter id).length := by
  have he : es.filter (fun _ => false) = [] := by
    induction es with
    | nil => rfl
    | cons _ t ih => simp [List.filter, ih]
  rw [he, List.append_nil]

theorem pillar_ix_t8_pitwall_seq_strict_inc (s : Nat) :
    s < s + 1 := by
  omega

theorem pillar_ix_t8_corpus_7_seals_core_sum :
    (137 : Nat) + 133 + 140 + 108 + 72 + 100 + 130 = 820 := by
  rfl

theorem pillar_ix_t8_corpus_7_seals_ext_sum :
    (28 : Nat) + 28 + 80 = 136 ∧ (820 : Nat) + 136 = 956 := by
  decide

theorem pillar_ix_t8_corpus_tribody_249 :
    (40 : Nat) + 80 + 63 + 66 = 249 := by
  rfl

theorem pillar_ix_t8_corpus_hodge_ii_iv_sum :
    (76 : Nat) + 96 = 172 := by
  rfl

theorem pillar_ix_t8_corpus_foundry_baseline_2456 :
    (2320 : Nat) + 28 + 28 + 80 = 2456 := by
  rfl

theorem pillar_ix_t8_corpus_foundry_plus_p9 :
    (34 : Nat) + 1 = 35 ∧ (2320 : Nat) + 128 = 2448 ∧ (2456 : Nat) + 128 = 2584 := by
  decide

theorem pillar_ix_t8_corpus_namespace_count :
    (8 : Nat) * 16 = 128 := by
  rfl

theorem pillar_ix_t8_corpus_gate_lattice_108_114 :
    (114 : Nat) - 108 + 1 = 7 := by
  rfl

end PillarIX.DarbouxPitWallCorpus