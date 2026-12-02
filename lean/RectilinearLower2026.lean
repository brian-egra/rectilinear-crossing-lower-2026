/-
  RectilinearLower2026.lean
  Standalone, zero-import, zero-sorry, zero-native_decide Lean 4.35.0 verification
  of the exact integer, finite-geometric, and Bernstein-polynomial components
  underlying the unconditional explicit lower bound

      nu_bar^* >= 0.3799726289794419... > 277 / 729

  for the asymptotic rectilinear crossing number constant of K_n.

  EXACT KERNEL SCOPE (explicit boundary between Lean, Python, and paper prose):
    1. Verified inside the Lean 4.35.0 kernel (this file):
       - Standalone integer arithmetic update identities matching the single-collinearity
         triangle-flip equations (and the odd balanced midpoint index arithmetic r = (n-3)/2).
       - Pure kernel-reducible (`rfl`, zero `native_decide`) geometric verification of
         all pairwise k-edge identities and all central-band identities B_k (including
         k = -1, recovering the full K_n LVWW/AFM identity) on five concrete non-convex
         general-position integer point sets of sizes n = 6, 7, 8, 9, 10.
       - Universal finite-n discrete Abel summation identity (by induction over List Int).
       - Exact rational cube-root upper bounds C_rat^3 >= c_CL for all four Crossing Lemma tiers:
           * Elementary Crossing Lemma CL(64):                       c_CL = 64,         C_rat = 4
           * Ackerman (2019) CL(29):                                 c_CL = 29,         C_rat = 9601/3125
           * Bungener-Kaufmann (2026 JGAA Thm 1 / arXiv:2409.01733v2 Thm 7): c_CL = 41209/1500, C_rat = 603481/200000
           * Bungener-Franz-Kaufmann-Pfister (GD 2026 Thm 17 & proof, pp. 33:13-33:14 / arXiv:2505.24364v2): c_CL = 17689/648, C_rat = 3010991/1000000
       - Universal integer Bernstein-basis positivity of BOTH P(u) > 0 and the ODE
         subsolution residual R(u) >= 0 for all integers alpha, beta >= 0 (which extends
         to the real interval [0, u0] directly via the polynomial identities in R[alpha, beta]
         evaluated at (alpha, beta) = (u, u0 - u) in the paper).
       - Exact rational endpoint evaluations P(u0), domain checks 9*(p/q)^6 <= 1 (inside
         the [4/9, 1/2] interval of AFMLS 2012 Corollary 3), exact rational lower-bound
         evaluations against the AFMLS tail 24*J_A(s) = 3*s^2 - (8/3)*s^(5/2) at rational
         square cutoffs t0 = (p/q)^2, strict > 277/729 inequalities, and 16-digit floor-truncated
         decimal lower bounds for all four tiers.

    2. Proved in paper/main.tex and cited from published literature (NOT formalized here):
       - General-n convex base cases, continuous-motion homotopy, and radial-walk discrete IVT
         (Andrzejak et al. 1998; Wagner 2008).
       - Odd-n minimizing-subsequence Helly selection, bounded convergence, and absolute-continuity
         ODE comparison on [0, t0].
       - External published theorems: AFMLS (2012, DCG 48:192-215, Cor. 3 & Thm. 3),
         Ackerman (2019), Bungener-Kaufmann (2026, JGAA 29(3):143-174 / arXiv:2409.01733v2),
         and Bungener-Franz-Kaufmann-Pfister (GD 2026, LIPIcs 396:33:1-33:17 / arXiv:2505.24364v2).
-/

namespace RectilinearLower2026

/-! ### Section 1: Arithmetic Flip-Update Identities, Concrete Finite-n Verification, Abel Summation -/

-- Standalone integer arithmetic update identities matching non-balanced single-collinearity flips
theorem id1_flip_k_eq_r (t cr Elt ek rest : Int)
    (h : 8 * cr + ((2 * t) ^ 2 + rest) = 8 * Elt + 4 * ek) :
    8 * (cr - t) + ((2 * t + 2) ^ 2 + rest) = 8 * Elt + 4 * (ek + 1) := by grind

theorem id1_flip_k_eq_r_succ (t cr Elt ek rest : Int)
    (h : 8 * cr + ((2 * t) ^ 2 + rest) = 8 * Elt + 4 * ek) :
    8 * (cr + t) + ((2 * t - 2) ^ 2 + rest) = 8 * (Elt + 1) + 4 * (ek - 1) := by grind

theorem id2_flip_r_eq_k1_far (d1 t2 cr Elt e1 rest : Int)
    (h : 4 * cr + (d1 * (2 * t2) + rest) = 8 * Elt + 4 * e1) :
    4 * (cr - (t2 - 1)) + ((d1 + 2) * (2 * t2) + rest) = 8 * Elt + 4 * (e1 + 1) := by grind

theorem id2_flip_r_eq_k1_adj (t1 t2 cr Elt e1 rest : Int)
    (h : 4 * cr + ((2 * t1) * (2 * t2) + rest) = 8 * Elt + 4 * e1) :
    4 * (cr - (t2 - 2) + t1) + ((2 * t1 + 2) * (2 * t2 - 2) + rest) = 8 * Elt + 4 * (e1 + 1) := by grind

theorem id2_flip_r_succ_eq_k1 (d1 t2 cr Elt e1 rest : Int)
    (h : 4 * cr + (d1 * (2 * t2) + rest) = 8 * Elt + 4 * e1) :
    4 * (cr + (t2 + 1)) + ((d1 - 2) * (2 * t2) + rest) = 8 * (Elt + 1) + 4 * (e1 - 1) := by grind

theorem id2_flip_r_eq_k2 (t1 d2 cr rhs rest : Int)
    (h : 4 * cr + ((2 * t1) * d2 + rest) = rhs) :
    4 * (cr - t1) + ((2 * t1) * (d2 + 2) + rest) = rhs := by grind

theorem id2_flip_r_succ_eq_k2 (t1 d2 cr rhs rest : Int)
    (h : 4 * cr + ((2 * t1) * d2 + rest) = rhs) :
    4 * (cr + t1) + ((2 * t1) * (d2 - 2) + rest) = rhs := by grind

-- Arithmetic index check for the odd balanced flip case r = (n - 3) / 2
theorem odd_balanced_flip_walk_eq (r : Int) :
    let n := 2 * r + 3
    (n - 2 - r = r + 1) ∧ (min r (n - 2 - r) = r) ∧ (min (r + 1) (n - 3 - r) = r) := by
  omega

-- Pure kernel `rfl` geometric verifier INCLUDING k = -1 (full K_n LVWW/AFM identity)
abbrev Pt := Int × Int

def orient (a b c : Pt) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def allNonCollinearPairs (a : Pt) : List Pt → Bool
  | [] => true
  | b :: rest => rest.all (fun c => decide (orient a b c ≠ 0)) && allNonCollinearPairs a rest

def inGeneralPosition : List Pt → Bool
  | [] => true
  | a :: rest => allNonCollinearPairs a rest && inGeneralPosition rest

def getPt (P : List Pt) (i : Nat) : Pt := P.getD i (0, 0)

def edgeLevel (P : List Pt) (i j : Nat) : Nat :=
  let n := P.length
  let pi := getPt P i; let pj := getPt P j
  let pos := P.foldl (fun acc pk => if decide (orient pi pj pk > 0) then acc + 1 else acc) 0
  let other := n - 2 - pos
  if pos ≤ other then pos else other

def edgesAtLevel (P : List Pt) (k : Nat) : List (Nat × Nat) :=
  let n := P.length
  let idxs := List.range n
  idxs.foldl (fun acc i =>
    acc ++ (idxs.filter (fun j => i < j && edgeLevel P i j == k)).map (fun j => (i, j))) []

/-- Edges with level >= kStart (so kStart = 0 corresponds to band B_{-1} = full K_n). -/
def edgesFrom (P : List Pt) (kStart : Nat) : List (Nat × Nat) :=
  let n := P.length
  let idxs := List.range n
  idxs.foldl (fun acc i =>
    acc ++ (idxs.filter (fun j => i < j && edgeLevel P i j ≥ kStart)).map (fun j => (i, j))) []

def segsCross (P : List Pt) (e1 e2 : Nat × Nat) : Bool :=
  if e1.1 == e2.1 || e1.1 == e2.2 || e1.2 == e2.1 || e1.2 == e2.2 then false
  else
    let a := getPt P e1.1; let b := getPt P e1.2
    let c := getPt P e2.1; let d := getPt P e2.2
    let o1 := orient a b c; let o2 := orient a b d
    let o3 := orient c d a; let o4 := orient c d b
    (decide (o1 > 0) != decide (o2 > 0)) && (decide (o3 > 0) != decide (o4 > 0))

def crSelf (P : List Pt) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: rest =>
      rest.foldl (fun acc e2 => if segsCross P e e2 then acc + 1 else acc) 0 + crSelf P rest

def crBetween (P : List Pt) (E1 E2 : List (Nat × Nat)) : Nat :=
  E1.foldl (fun acc e1 =>
    acc + E2.foldl (fun acc2 e2 => if segsCross P e1 e2 then acc2 + 1 else acc2) 0) 0

def degIn (E : List (Nat × Nat)) (i : Nat) : Nat :=
  E.foldl (fun acc e => if e.1 == i || e.2 == i then acc + 1 else acc) 0

def degDot (n : Nat) (E1 E2 : List (Nat × Nat)) : Nat :=
  (List.range n).foldl (fun acc i => acc + degIn E1 i * degIn E2 i) 0

/-- Verifies all pairwise k-edge identities and all central bands B_k for k = -1, 0, ..., m
    (kStart = k + 1 in 0..m+1, so kStart = 0 is B_{-1} = full K_n). -/
def verifyAllIdentitiesInclFullKn (P : List Pt) : Bool :=
  let n := P.length
  let m := (n - 2) / 2
  let isEven := n % 2 == 0
  let levels := List.range (m + 1)
  let Es := levels.map (fun k => edgesAtLevel P k)
  let getE (k : Nat) := Es.getD k []
  let eCnt (k : Nat) := (getE k).length
  let Elt (k : Nat) := (List.range k).foldl (fun acc j => acc + eCnt j) 0
  let okPairs := levels.all (fun k1 =>
    let E1 := getE k1
    let isH1 := isEven && (k1 == m)
    let okSelf :=
      if isH1 then 8 * crSelf P E1 + degDot n E1 E1 == n * (n - 1)
      else 8 * crSelf P E1 + degDot n E1 E1 == 8 * Elt k1 + 4 * eCnt k1
    let okCross := (levels.filter (fun k2 => k1 < k2)).all (fun k2 =>
      let E2 := getE k2
      let isH2 := isEven && (k2 == m)
      if isH2 then 4 * crBetween P E1 E2 + degDot n E1 E2 == 4 * Elt k1 + 2 * eCnt k1
      else 4 * crBetween P E1 E2 + degDot n E1 E2 == 8 * Elt k1 + 4 * eCnt k1)
    okSelf && okCross)
  let bandStarts := List.range (m + 2)
  let okBands := bandStarts.all (fun kStart =>
    let Bk := edgesFrom P kStart
    let crBk := crSelf P Bk
    let ddBk := degDot n Bk Bk
    let jMax := (n - 3) / 2
    let rhsSum := (List.range (jMax + 1)).foldl (fun acc j =>
      if j ≥ kStart then acc + (n - 2 * j - 2) * (8 * Elt j + 4 * eCnt j) else acc) 0
    let rhs := (if isEven && kStart ≤ m then n * (n - 1) else 0) + rhsSum
    8 * crBk + ddBk == rhs)
  inGeneralPosition P && okPairs && okBands

def testEven6 : List Pt :=
  [(5, -10), (6, 1), (-11, -12), (-10, -6), (-5, 4), (7, -12)]
def testOdd7 : List Pt :=
  [(8, -10), (11, -2), (-10, 5), (5, -3), (-3, 2), (-8, 8), (10, 10)]
def testEven8 : List Pt :=
  [(-2, -4), (-8, -6), (12, -2), (-9, -10), (0, -9), (-1, -1), (7, -4), (-11, 11)]
def testOdd9 : List Pt :=
  [(6, -3), (-12, 10), (-1, -1), (2, 1), (-10, 0), (6, 5), (3, -9), (1, 4), (12, 7)]
def testEven10 : List Pt :=
  [(-10, 0), (0, 7), (2, 4), (-4, 5), (-12, 9), (11, -9), (9, 5), (12, -4), (12, 8), (-2, -9)]

theorem concrete_ids_incl_Kn_even6  : verifyAllIdentitiesInclFullKn testEven6  = true := rfl
theorem concrete_ids_incl_Kn_odd7   : verifyAllIdentitiesInclFullKn testOdd7   = true := rfl
theorem concrete_ids_incl_Kn_even8  : verifyAllIdentitiesInclFullKn testEven8  = true := rfl
theorem concrete_ids_incl_Kn_odd9   : verifyAllIdentitiesInclFullKn testOdd9   = true := rfl
theorem concrete_ids_incl_Kn_even10 : verifyAllIdentitiesInclFullKn testEven10 = true := rfl

-- Universal discrete Abel summation identity for arbitrary finite sequences E_0, ..., E_{k0}:
--   sum_{j=0}^{k0} (n - 2j - 2) * E_j = (n - 2*k0 - 2) * S_{k0} + 2 * sum_{j=0}^{k0 - 1} S_j
def weightedSum (w0 : Int) : List Int → Int
  | [] => 0
  | x :: xs => w0 * x + weightedSum (w0 - 2) xs

def abelRhs (w0 acc : Int) : List Int → Int
  | [] => (w0 + 2) * acc
  | x :: xs => 2 * acc + abelRhs (w0 - 2) (acc + x) xs

theorem abel_summation_gen (w0 acc : Int) (xs : List Int) :
    weightedSum w0 xs + (w0 + 2) * acc = abelRhs w0 acc xs := by
  induction xs generalizing w0 acc with
  | nil => simp [weightedSum, abelRhs]
  | cons x xs ih =>
    simp only [weightedSum, abelRhs]
    have h := ih (w0 - 2) (acc + x)
    grind

theorem abel_summation_exact (n : Int) (xs : List Int) :
    weightedSum (n - 2) xs = abelRhs (n - 2) 0 xs := by
  have h := abel_summation_gen (n - 2) 0 xs
  grind

/-! ### Section 2: Unconditional Explicit Lower Bounds Strictly Above 277/729 -/

-- 2.1 Exact rational cube-root upper bounds C_rat^3 >= c_CL
theorem cube_bound_CL64 : (4 : Int) ^ 3 = 64 := by decide
theorem cube_bound_CL29 : (9601 : Int) ^ 3 > 29 * (3125 : Int) ^ 3 := by decide
theorem cube_bound_BK24_thm7 : 1500 * (603481 : Int) ^ 3 > 41209 * (200000 : Int) ^ 3 := by decide
theorem cube_bound_GD26_thm17 : 648 * (3010991 : Int) ^ 3 > 17689 * (1000000 : Int) ^ 3 := by decide

-- 2.2 Universal Bernstein-basis positivity helpers over Int (all alpha, beta >= 0)
private theorem pow_nonneg_int {x : Int} (hx : x ≥ 0) : ∀ k : Nat, x ^ k ≥ 0
  | 0 => by grind
  | k + 1 => by
      have ih := pow_nonneg_int hx k
      have : x ^ (k + 1) = x ^ k * x := by grind
      rw [this]; exact Int.mul_nonneg ih hx

private theorem pow_pos_int {x : Int} (hx : x > 0) : ∀ k : Nat, x ^ k > 0
  | 0 => by grind
  | k + 1 => by
      have ih := pow_pos_int hx k
      have : x ^ (k + 1) = x ^ k * x := by grind
      rw [this]; exact Int.mul_pos ih hx

private theorem term_nonneg {c al be : Int} (hc : c ≥ 0) (hal : al ≥ 0) (hbe : be ≥ 0) (i j : Nat) :
    c * al ^ i * be ^ j ≥ 0 := by
  have h1 := Int.mul_nonneg hc (pow_nonneg_int hal i)
  exact Int.mul_nonneg h1 (pow_nonneg_int hbe j)

theorem bernstein2_pos (c0 c1 c2 al be : Int)
    (h0 : c0 > 0) (h1 : c1 > 0) (h2 : c2 > 0)
    (hal : al ≥ 0) (hbe : be ≥ 0) (hs : al + be > 0) :
    c0 * be ^ 2 + c1 * al * be + c2 * al ^ 2 > 0 := by
  have t0 : c0 * be ^ 2 ≥ 0 := Int.mul_nonneg (Int.le_of_lt h0) (pow_nonneg_int hbe 2)
  have t1 : c1 * al * be ≥ 0 := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt h1) hal) hbe
  have t2 : c2 * al ^ 2 ≥ 0 := Int.mul_nonneg (Int.le_of_lt h2) (pow_nonneg_int hal 2)
  by_cases h : al > 0
  · have h2p : c2 * al ^ 2 > 0 := Int.mul_pos h2 (pow_pos_int h 2)
    omega
  · have hb : be > 0 := by omega
    have h0p : c0 * be ^ 2 > 0 := Int.mul_pos h0 (pow_pos_int hb 2)
    omega

theorem bernstein3_pos (c0 c1 c2 c3 al be : Int)
    (h0 : c0 > 0) (h1 : c1 > 0) (h2 : c2 > 0) (h3 : c3 > 0)
    (hal : al ≥ 0) (hbe : be ≥ 0) (hs : al + be > 0) :
    c0 * be ^ 3 + c1 * al * be ^ 2 + c2 * al ^ 2 * be + c3 * al ^ 3 > 0 := by
  have t0 : c0 * be ^ 3 ≥ 0 := Int.mul_nonneg (Int.le_of_lt h0) (pow_nonneg_int hbe 3)
  have t1 : c1 * al * be ^ 2 ≥ 0 := by
    have := term_nonneg (Int.le_of_lt h1) hal hbe 1 2; grind
  have t2 : c2 * al ^ 2 * be ≥ 0 := by
    have := term_nonneg (Int.le_of_lt h2) hal hbe 2 1; grind
  have t3 : c3 * al ^ 3 ≥ 0 := Int.mul_nonneg (Int.le_of_lt h3) (pow_nonneg_int hal 3)
  by_cases h : al > 0
  · have h3p : c3 * al ^ 3 > 0 := Int.mul_pos h3 (pow_pos_int h 3)
    omega
  · have hb : be > 0 := by omega
    have h0p : c0 * be ^ 3 > 0 := Int.mul_pos h0 (pow_pos_int hb 3)
    omega

theorem bernstein4_raw_nonneg (r0 r1 r2 r3 r4 al be : Int)
    (h0 : r0 ≥ 0) (h1 : r1 ≥ 0) (h2 : r2 ≥ 0) (h3 : r3 ≥ 0) (h4 : r4 ≥ 0)
    (hal : al ≥ 0) (hbe : be ≥ 0) :
    al ^ 2 * (r0 * be ^ 4 + r1 * al * be ^ 3 + r2 * al ^ 2 * be ^ 2
              + r3 * al ^ 3 * be + r4 * al ^ 4) ≥ 0 := by
  have t0 := term_nonneg h0 hal hbe 0 4
  have t1 := term_nonneg h1 hal hbe 1 3
  have t2 := term_nonneg h2 hal hbe 2 2
  have t3 := term_nonneg h3 hal hbe 3 1
  have t4 := term_nonneg h4 hal hbe 4 0
  have ha2 := pow_nonneg_int hal 2
  have hsum : r0 * be ^ 4 + r1 * al * be ^ 3 + r2 * al ^ 2 * be ^ 2
              + r3 * al ^ 3 * be + r4 * al ^ 4 ≥ 0 := by grind
  exact Int.mul_nonneg ha2 hsum

theorem bernstein7_raw_nonneg (r0 r1 r2 r3 r4 r5 r6 r7 al be : Int)
    (h0 : r0 ≥ 0) (h1 : r1 ≥ 0) (h2 : r2 ≥ 0) (h3 : r3 ≥ 0)
    (h4 : r4 ≥ 0) (h5 : r5 ≥ 0) (h6 : r6 ≥ 0) (h7 : r7 ≥ 0)
    (hal : al ≥ 0) (hbe : be ≥ 0) :
    al ^ 2 * (r0 * be ^ 7 + r1 * al * be ^ 6 + r2 * al ^ 2 * be ^ 5 + r3 * al ^ 3 * be ^ 4
              + r4 * al ^ 4 * be ^ 3 + r5 * al ^ 5 * be ^ 2 + r6 * al ^ 6 * be + r7 * al ^ 7) ≥ 0 := by
  have t0 := term_nonneg h0 hal hbe 0 7
  have t1 := term_nonneg h1 hal hbe 1 6
  have t2 := term_nonneg h2 hal hbe 2 5
  have t3 := term_nonneg h3 hal hbe 3 4
  have t4 := term_nonneg h4 hal hbe 4 3
  have t5 := term_nonneg h5 hal hbe 5 2
  have t6 := term_nonneg h6 hal hbe 6 1
  have t7 := term_nonneg h7 hal hbe 7 0
  have ha2 := pow_nonneg_int hal 2
  have hsum : r0 * be ^ 7 + r1 * al * be ^ 6 + r2 * al ^ 2 * be ^ 5 + r3 * al ^ 3 * be ^ 4
              + r4 * al ^ 4 * be ^ 3 + r5 * al ^ 5 * be ^ 2 + r6 * al ^ 6 * be + r7 * al ^ 7 ≥ 0 := by grind
  exact Int.mul_nonneg ha2 hsum

-- 2.3 Tier 1: Elementary CL(64), C_rat = 4, P(u) = 1/2 - (1/2)u - (1/10)u^2, t0 = (7/25)^2 = 49/625
def Pn_CL64 (al be : Int) : Int :=
  let s := al + be
  762939453125 * s ^ 2 - 4689453125 * al * s - 5764801 * al ^ 2

def res_CL64 (al be : Int) : Int :=
  let s := al + be
  let Pn := Pn_CL64 al be
  let Pun := 762939453125 * s ^ 2 - 9378906250 * al * s - 17294403 * al ^ 2
  1525878906250 ^ 3 * s ^ 6 - 114488601684570312500000 * al * s ^ 3 * Pn - 8 * Pn ^ 2 * Pun

theorem P_pos_interval_CL64 (al be : Int) (hal : al ≥ 0) (hbe : be ≥ 0) (hs : al + be > 0) :
    Pn_CL64 al be > 0 := by
  have hid : Pn_CL64 al be = 762939453125 * be ^ 2 + 1521189453125 * al * be + 758244235199 * al ^ 2 := by
    simp only [Pn_CL64]; grind
  rw [hid]
  exact bernstein2_pos _ _ _ al be (by decide) (by decide) (by decide) hal hbe hs

theorem bernstein_subsol_CL64 (al be : Int) (hal : al ≥ 0) (hbe : be ≥ 0) :
    res_CL64 al be ≥ 0 := by
  have hid : res_CL64 al be =
      110730297608 * (al ^ 2 * (0 * be ^ 4
        + 2980232238769531250 * al * be ^ 3
        + 8991987609863281250 * al ^ 2 * be ^ 2
        + 9043368578433593750 * al ^ 3 * be
        + 3031613248863705353 * al ^ 4)) := by
    simp only [res_CL64, Pn_CL64]; grind
  have hb := bernstein4_raw_nonneg 0 2980232238769531250 8991987609863281250
    9043368578433593750 3031613248863705353 al be
    (by decide) (by decide) (by decide) (by decide) (by decide) hal hbe
  omega

-- 2.4 Tier 2: Ackerman (2019) CL(29), C_rat = 9601/3125, cubic P(u), t0 = (11/30)^2 = 121/900
def Pn_CL29 (al be : Int) : Int :=
  let s := al + be
  17714700000000000000 * s ^ 3
    - 245938194453600000 * al * s ^ 2
    - 682947394866000 * al ^ 2 * s
    + 3138428376721 * al ^ 3

def res_CL29 (al be : Int) : Int :=
  let s := al + be
  let Pn := Pn_CL29 al be
  let Pun := 17714700000000000000 * s ^ 3
    - 491876388907200000 * al * s ^ 2
    - 2048842184598000 * al ^ 2 * s
    + 12553713506884 * al ^ 3
  35429400000000000000 ^ 3 * s ^ 9
    - 139415082665190013440000000000000000000 * al * s ^ 5 * Pn
    - 8 * Pn ^ 2 * Pun

theorem P_pos_interval_CL29 (al be : Int) (hal : al ≥ 0) (hbe : be ≥ 0) (hs : al + be > 0) :
    Pn_CL29 al be > 0 := by
  have hid : Pn_CL29 al be =
      17714700000000000000 * be ^ 3
      + 52898161805546400000 * al * be ^ 2
      + 52651540663697934000 * al ^ 2 * be
      + 17468081996579910721 * al ^ 3 := by
    simp only [Pn_CL29]; grind
  rw [hid]
  exact bernstein3_pos _ _ _ _ al be (by decide) (by decide) (by decide) (by decide) hal hbe hs

theorem bernstein_subsol_CL29 (al be : Int) (hal : al ≥ 0) (hbe : be ≥ 0) :
    res_CL29 al be ≥ 0 := by
  have hid : res_CL29 al be =
      6859484192 * (al ^ 2 * (
        112506370716279312000000000000000000000000 * be ^ 7
        + 832926357328106828371845888000000000000000 * al * be ^ 6
        + 3064175129281654344574909356480000000000000 * al ^ 2 * be ^ 5
        + 6764710901090330202706269473172480000000000 * al ^ 3 * be ^ 4
        + 9137884699924786710890286230796814800000000 * al ^ 4 * be ^ 3
        + 7335878422349135965392490178100395484000000 * al ^ 5 * be ^ 2
        + 3206084251917945105134816486706584362921500 * al ^ 6 * be
        + 587134771072948266193300035476486002857419 * al ^ 7)) := by
    simp only [res_CL29, Pn_CL29]; grind
  have hb := bernstein7_raw_nonneg
    112506370716279312000000000000000000000000
    832926357328106828371845888000000000000000
    3064175129281654344574909356480000000000000
    6764710901090330202706269473172480000000000
    9137884699924786710890286230796814800000000
    7335878422349135965392490178100395484000000
    3206084251917945105134816486706584362921500
    587134771072948266193300035476486002857419
    al be (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hal hbe
  omega

-- 2.5 Tier 3: Bungener-Kaufmann (2026 JGAA Thm 1 / arXiv:2409.01733v2 Thm 7, 1500/41209),
--     C_rat = 603481/200000, cubic P(u), t0 = (37/99)^2 = 1369/9801
def Pn_BK24 (al be : Int) : Int :=
  let s := al + be
  64464354306627584047912800000 * s ^ 3
    - 948766559908506649829498331 * al * s ^ 2
    - 2792996902331652344960016 * al ^ 2 * s
    + 13692540172147273384480 * al ^ 3

def res_BK24 (al be : Int) : Int :=
  let s := al + be
  let Pn := Pn_BK24 al be
  let Pun := 64464354306627584047912800000 * s ^ 3
    - 1897533119817013299658996662 * al * s ^ 2
    - 8378990706994957034880048 * al ^ 2 * s
    + 54770160688589093537920 * al ^ 3
  128928708613255168095825600000 ^ 3 * s ^ 9
    - 1957171957511109708037041202199377810512418932273177600000 * al * s ^ 5 * Pn
    - 8 * Pn ^ 2 * Pun

theorem P_pos_interval_BK24 (al be : Int) (hal : al ≥ 0) (hbe : be ≥ 0) (hs : al + be > 0) :
    Pn_BK24 al be > 0 := by
  have hid : Pn_BK24 al be =
      64464354306627584047912800000 * be ^ 3
      + 192444296359974245493908901669 * al * be ^ 2
      + 191492736803163407191734443322 * al ^ 2 * be
      + 63512808442356917893011726133 * al ^ 3 := by
    simp only [Pn_BK24]; grind
  rw [hid]
  exact bernstein3_pos _ _ _ _ al be (by decide) (by decide) (by decide) (by decide) hal hbe hs

theorem bernstein_subsol_BK24 (al be : Int) (hal : al ≥ 0) (hbe : be ≥ 0) :
    res_BK24 al be ≥ 0 := by
  have hid : res_BK24 al be =
      56199671262736 * (al ^ 2 * (
        786646328607690845950493188956777758937197873782859453173467600000 * be ^ 7
        + 5517501505375971962525121186750010636954704536295997592113897114371 * al * be ^ 6
        + 19781671210898932951849388960989241975369443208844852274364731661322 * al ^ 2 * be ^ 5
        + 43678462227143269126498845636229311102409070347742536741003868560389 * al ^ 3 * be ^ 4
        + 59714446256185314861851642105436876810740525318714701314953385326700 * al ^ 4 * be ^ 3
        + 48646327935971054640628476187225782895966912053088503849907680141021 * al ^ 5 * be ^ 2
        + 21553294690286522349412999855458283217944014156207530458550712814314 * al ^ 6 * be
        + 3993766817486703545662364613351510819496287527244779143431716482555 * al ^ 7)) := by
    simp only [res_BK24, Pn_BK24]; grind
  have hb := bernstein7_raw_nonneg
    786646328607690845950493188956777758937197873782859453173467600000
    5517501505375971962525121186750010636954704536295997592113897114371
    19781671210898932951849388960989241975369443208844852274364731661322
    43678462227143269126498845636229311102409070347742536741003868560389
    59714446256185314861851642105436876810740525318714701314953385326700
    48646327935971054640628476187225782895966912053088503849907680141021
    21553294690286522349412999855458283217944014156207530458550712814314
    3993766817486703545662364613351510819496287527244779143431716482555
    al be (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hal hbe
  omega

-- 2.6 Tier 4 (Main Theorem): Bungener-Franz-Kaufmann-Pfister (GD 2026 / LIPIcs 396, Thm 17 & proof, pp. 33:13-33:14, 648/17689),
--     C_rat = 3010991/1000000, cubic P(u), t0 = (115/307)^2 = 13225/94249
def Pn_GD26 (al be : Int) : Int :=
  let s := al + be
  4485805919618252000961770380806400 * s ^ 3
    - 66485632588061929669009728120431 * al * s ^ 2
    - 197140582732174783368235400000 * al ^ 2 * s
    + 1082034581331003349375000000 * al ^ 3

def res_GD26 (al be : Int) : Int :=
  let s := al + be
  let Pn := Pn_GD26 al be
  let Pun := 4485805919618252000961770380806400 * s ^ 3
    - 132971265176123859338019456240862 * al * s ^ 2
    - 591421748196524350104706200000 * al ^ 2 * s
    + 4328138325324013397500000000 * al ^ 3
  8971611839236504001923540761612800 ^ 3 * s ^ 9
    - 9543732615458955783378685618729902295721971428325537708483057868800 * al * s ^ 5 * Pn
    - 8 * Pn ^ 2 * Pun

theorem P_pos_interval_GD26 (al be : Int) (hal : al ≥ 0) (hbe : be ≥ 0) (hs : al + be > 0) :
    Pn_GD26 al be > 0 := by
  have hid : Pn_GD26 al be =
      4485805919618252000961770380806400 * be ^ 3
      + 13390932126266694073216301414298769 * al * be ^ 2
      + 13324249353095899968763923450778338 * al ^ 2 * be
      + 4419124228482039227512741792285969 * al ^ 3 := by
    simp only [Pn_GD26]; grind
  rw [hid]
  exact bernstein3_pos _ _ _ _ al be (by decide) (by decide) (by decide) (by decide) hal hbe hs

theorem bernstein_subsol_GD26 (al be : Int) (hal : al ≥ 0) (hbe : be ≥ 0) :
    res_GD26 al be ≥ 0 := by
  have hid : res_GD26 al be =
      1252975764496 * (al ^ 2 * (
        38167663359336633295146526734139927710266135142510699539422658338903047781247740800 * be ^ 7
        + 182732814248474459404964831870467525636646162875250822869545051872202988451248458511 * al * be ^ 6
        + 346635668022475563282600032056996663977838817306099095962054589114640513470224094266 * al ^ 2 * be ^ 5
        + 328039772601670503050433409437880897639095394191811128649323860288654141368564521665 * al ^ 3 * be ^ 4
        + 164588692621102984135382033854500087233548011597215148442336452729988402453315386220 * al ^ 4 * be ^ 3
        + 52412841582028836539028189946719845935459446709949496121979592542661545488275650465 * al ^ 5 * be ^ 2
        + 19263597586753811060674904487502108169520188630857187351383517525168477978499323066 * al ^ 6 * be
        + 5470193157462838574589103186012442869767326709881105647024494255181766375197913711 * al ^ 7)) := by
    simp only [res_GD26, Pn_GD26]; grind
  have hb := bernstein7_raw_nonneg
    38167663359336633295146526734139927710266135142510699539422658338903047781247740800
    182732814248474459404964831870467525636646162875250822869545051872202988451248458511
    346635668022475563282600032056996663977838817306099095962054589114640513470224094266
    328039772601670503050433409437880897639095394191811128649323860288654141368564521665
    164588692621102984135382033854500087233548011597215148442336452729988402453315386220
    52412841582028836539028189946719845935459446709949496121979592542661545488275650465
    19263597586753811060674904487502108169520188630857187351383517525168477978499323066
    5470193157462838574589103186012442869767326709881105647024494255181766375197913711
    al be (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hal hbe
  omega

-- 2.7 Exact endpoint evaluations, AFMLS domain checks, and exact rational lower bounds
def checkPeval3 (Cn Cd b2n b2d b3n b3d p q pn pd : Int) : Bool :=
  let u0n := p ^ 4; let u0d := q ^ 4
  let D := 8 * Cd * b2d * b3d * u0d ^ 3
  let t0 := 4 * Cd * b2d * b3d * u0d ^ 3
  let t1 := Cn * b2d * b3d * u0n * u0d ^ 2
  let t2 := 8 * Cd * b2n * b3d * u0n ^ 2 * u0d
  let t3 := 8 * Cd * b2d * b3n * u0n ^ 3
  (t0 - t1 + t2 + t3) * pd == pn * D

/-- Exact rational check for:
      277/729 + 24 * (p/q)^12 * (pn/pd)^3 - 3 * (p/q)^12 + (8/3) * (p/q)^15 = totn / totd
    against the published AFMLS (2012, Cor. 3) tail 24*J_A(s) = 3*s^2 - (8/3)*s^(5/2) at s = (p/q)^6. -/
def checkAfmlsOdeBound (p q pn pd totn totd : Int) : Bool :=
  let D := 729 * q ^ 15 * pd ^ 3
  let term_base := 277 * q ^ 15 * pd ^ 3
  let term_sub  := 24 * 729 * p ^ 12 * q ^ 3 * pn ^ 3
  let term_s2   := 3 * 729 * p ^ 12 * q ^ 3 * pd ^ 3
  let term_s52  := 8 * 243 * p ^ 15 * pd ^ 3
  let lhs_num   := term_base + term_sub - term_s2 + term_s52
  lhs_num * totd == totn * D

theorem domain_CL64 : 9 * (7 : Int) ^ 6 ≤ 25 ^ 6 := by decide
theorem domain_CL29 : 9 * (11 : Int) ^ 6 ≤ 30 ^ 6 := by decide
theorem domain_BK24 : 9 * (37 : Int) ^ 6 ≤ 99 ^ 6 := by decide
theorem domain_GD26 : 9 * (115 : Int) ^ 6 ≤ 307 ^ 6 := by decide

theorem Peval_CL64 : checkPeval3 4 1 (-1) 10 0 1 7 25 758244235199 1525878906250 = true := by decide
theorem Peval_CL29 : checkPeval3 9601 3125 (-59) 1000 15 1000 11 30 17468081996579910721 35429400000000000000 = true := by decide
theorem Peval_BK24 : checkPeval3 603481 200000 (-5691) 100000 143 10000 37 99 63512808442356917893011726133 128928708613255168095825600000 = true := by decide
theorem Peval_GD26 : checkPeval3 3010991 1000000 (-1417) 25000 79 5000 115 307 4419124228482039227512741792285969 8971611839236504001923540761612800 = true := by decide

-- Tier 1 (Elementary CL(64))
def totNum_CL64 : Int := 7332128965316683930235109620832807402854866959680844863
def totDen_CL64 : Int := 19296469329637029599400221968608093447983264923095703125

theorem uncond_afmls_CL64_exact :
    checkAfmlsOdeBound 7 25 758244235199 1525878906250 totNum_CL64 totDen_CL64 = true := by decide

theorem uncond_afmls_CL64_gt_277_729 :
    totNum_CL64 * 729 > 277 * totDen_CL64 := by decide

theorem uncond_afmls_CL64_dec16 :
    totNum_CL64 * 10000000000000000 > 3799725659686057 * totDen_CL64 := by decide

-- Tier 2 (Ackerman 2019 CL(29))
def totNum_CL29 : Int := 374185971727279058653053104678664939789016144253111771332758840866230931281
def totDen_CL29 : Int := 984770902183611232881000000000000000000000000000000000000000000000000000000

theorem uncond_afmls_CL29_exact :
    checkAfmlsOdeBound 11 30 17468081996579910721 35429400000000000000 totNum_CL29 totDen_CL29 = true := by decide

theorem uncond_afmls_CL29_gt_277_729 :
    totNum_CL29 * 729 > 277 * totDen_CL29 := by decide

theorem uncond_afmls_CL29_dec16 :
    totNum_CL29 * 10000000000000000 > 3799726117999288 * totDen_CL29 := by decide

-- Tier 3 (Bungener-Kaufmann 2026 JGAA Thm 1 / arXiv:2409.01733v2 Thm 7, 1500/41209)
def totNum_BK24 : Int :=
  30075461678750459612657871614513315416597554643693016026411878388404599626776478113980290470709766055680787997
def totDen_BK24 : Int :=
  79151653434122602277006653190483722535772386680340592644448636083604581626691418745479881347584000000000000000

theorem uncond_afmls_BK24_exact :
    checkAfmlsOdeBound 37 99 63512808442356917893011726133 128928708613255168095825600000
      totNum_BK24 totDen_BK24 = true := by decide

theorem uncond_afmls_BK24_gt_277_729 :
    totNum_BK24 * 729 > 277 * totDen_BK24 := by decide

theorem uncond_afmls_BK24_dec16 :
    totNum_BK24 * 10000000000000000 > 3799726268988438 * totDen_BK24 := by decide

theorem uncond_afmls_BK24_gain_gt_61741e12 :
    (totNum_BK24 * 729 - 277 * totDen_BK24) * 1000000000000
      > 61741 * 729 * totDen_BK24 := by decide

-- Tier 4 (Main Theorem — Bungener-Franz-Kaufmann-Pfister GD 2026 / LIPIcs 396, Thm 17 & proof, pp. 33:13-33:14, 648/17689)
def totNum_GD26 : Int :=
  1121609711130013729035045869727778847972149724646600196665721354061959427023176043475249603563832221175266088153970549956524226707
def totDen_GD26 : Int :=
  2951817119413349665532557692344340401654275809113351316538275184780869132765209025673307038099160732384832471552522906022617022464

theorem uncond_afmls_GD26_exact :
    checkAfmlsOdeBound 115 307 4419124228482039227512741792285969 8971611839236504001923540761612800
      totNum_GD26 totDen_GD26 = true := by decide

theorem uncond_afmls_GD26_gt_277_729 :
    totNum_GD26 * 729 > 277 * totDen_GD26 := by decide

theorem uncond_afmls_GD26_dec16 :
    totNum_GD26 * 10000000000000000 > 3799726289794419 * totDen_GD26 := by decide

theorem uncond_afmls_GD26_gain_gt_6382169e14 :
    (totNum_GD26 * 729 - 277 * totDen_GD26) * 100000000000000
      > 6382169 * 729 * totDen_GD26 := by decide

end RectilinearLower2026

#print axioms RectilinearLower2026.odd_balanced_flip_walk_eq
#print axioms RectilinearLower2026.concrete_ids_incl_Kn_even6
#print axioms RectilinearLower2026.concrete_ids_incl_Kn_odd7
#print axioms RectilinearLower2026.concrete_ids_incl_Kn_even8
#print axioms RectilinearLower2026.concrete_ids_incl_Kn_odd9
#print axioms RectilinearLower2026.concrete_ids_incl_Kn_even10
#print axioms RectilinearLower2026.abel_summation_exact
#print axioms RectilinearLower2026.cube_bound_CL64
#print axioms RectilinearLower2026.cube_bound_CL29
#print axioms RectilinearLower2026.cube_bound_BK24_thm7
#print axioms RectilinearLower2026.cube_bound_GD26_thm17
#print axioms RectilinearLower2026.P_pos_interval_CL64
#print axioms RectilinearLower2026.P_pos_interval_CL29
#print axioms RectilinearLower2026.P_pos_interval_BK24
#print axioms RectilinearLower2026.P_pos_interval_GD26
#print axioms RectilinearLower2026.bernstein_subsol_CL64
#print axioms RectilinearLower2026.bernstein_subsol_CL29
#print axioms RectilinearLower2026.bernstein_subsol_BK24
#print axioms RectilinearLower2026.bernstein_subsol_GD26
#print axioms RectilinearLower2026.uncond_afmls_CL64_exact
#print axioms RectilinearLower2026.uncond_afmls_CL64_dec16
#print axioms RectilinearLower2026.uncond_afmls_CL29_exact
#print axioms RectilinearLower2026.uncond_afmls_CL29_dec16
#print axioms RectilinearLower2026.uncond_afmls_BK24_exact
#print axioms RectilinearLower2026.uncond_afmls_BK24_dec16
#print axioms RectilinearLower2026.uncond_afmls_GD26_exact
#print axioms RectilinearLower2026.uncond_afmls_GD26_gt_277_729
#print axioms RectilinearLower2026.uncond_afmls_GD26_dec16
#print axioms RectilinearLower2026.uncond_afmls_GD26_gain_gt_6382169e14
