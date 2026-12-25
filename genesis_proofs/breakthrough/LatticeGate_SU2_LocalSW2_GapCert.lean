/-!
  LatticeGate SU(2) Local-SW2 Knabe Finite-Size Certificate (Lean 4.34.1)
  N=6 PBC j=1/2 ladder, g^2 = 3/2, 4-site local block projection, threshold = 137/10 = 13.70.
  All arithmetic exact Int; zero sorry; no Mathlib.
  SW2 positive certificate: G = 100*(Hloc_sw2 - 13.7 I) is symmetric strictly diagonally
  dominant after congruence with positive integer diagonal d, so G > 0. Hence
  Hloc_sw2 = G + 13.7 I > 0 and M_sw2 = Hloc_sw2*(Hloc_sw2 - 13.7 I) > 0.
  SW1 negative certificate: integer vector v has v^T (Hloc_sw1^2 - 13.7 Hloc_sw1) v < 0.
-/

namespace LatticeGate.SU2_LocalSW2_GapCert

structure Q where
  num : Int
  den : Int
  deriving DecidableEq, Repr

def thresholdQ : Q := ⟨137, 10⟩
def matGet (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

def H2_int : List (List Int) := [
  [(1671 : Int), (-95 : Int), (-95 : Int), (-43 : Int), (-95 : Int), (23 : Int), (-43 : Int), (8 : Int), (-95 : Int), (4 : Int), (23 : Int), (1 : Int), (-43 : Int), (1 : Int), (8 : Int), (-1 : Int)],
  [(-95 : Int), (1741 : Int), (-19 : Int), (37 : Int), (-37 : Int), (95 : Int), (-27 : Int), (-14 : Int), (-12 : Int), (137 : Int), (15 : Int), (7 : Int), (0 : Int), (65 : Int), (4 : Int), (-1 : Int)],
  [(-95 : Int), (-19 : Int), (1741 : Int), (37 : Int), (-19 : Int), (-17 : Int), (37 : Int), (3 : Int), (-37 : Int), (18 : Int), (95 : Int), (3 : Int), (-27 : Int), (10 : Int), (-14 : Int), (-1 : Int)],
  [(-43 : Int), (37 : Int), (37 : Int), (1875 : Int), (-27 : Int), (-25 : Int), (1 : Int), (57 : Int), (0 : Int), (3 : Int), (0 : Int), (93 : Int), (1 : Int), (0 : Int), (0 : Int), (-18 : Int)],
  [(-95 : Int), (-37 : Int), (-19 : Int), (-27 : Int), (1741 : Int), (95 : Int), (37 : Int), (-14 : Int), (-19 : Int), (18 : Int), (-17 : Int), (10 : Int), (37 : Int), (3 : Int), (3 : Int), (-1 : Int)],
  [(23 : Int), (95 : Int), (-17 : Int), (-25 : Int), (95 : Int), (2066 : Int), (-25 : Int), (-24 : Int), (15 : Int), (6 : Int), (11 : Int), (6 : Int), (0 : Int), (35 : Int), (-1 : Int), (0 : Int)],
  [(-43 : Int), (-27 : Int), (37 : Int), (1 : Int), (37 : Int), (-25 : Int), (1875 : Int), (57 : Int), (-27 : Int), (13 : Int), (-25 : Int), (0 : Int), (1 : Int), (0 : Int), (57 : Int), (0 : Int)],
  [(8 : Int), (-14 : Int), (3 : Int), (57 : Int), (-14 : Int), (-24 : Int), (57 : Int), (1997 : Int), (4 : Int), (4 : Int), (-1 : Int), (-35 : Int), (0 : Int), (0 : Int), (0 : Int), (55 : Int)],
  [(-95 : Int), (-12 : Int), (-37 : Int), (0 : Int), (-19 : Int), (15 : Int), (-27 : Int), (4 : Int), (1741 : Int), (137 : Int), (95 : Int), (65 : Int), (37 : Int), (7 : Int), (-14 : Int), (-1 : Int)],
  [(4 : Int), (137 : Int), (18 : Int), (3 : Int), (18 : Int), (6 : Int), (13 : Int), (4 : Int), (137 : Int), (2067 : Int), (6 : Int), (43 : Int), (3 : Int), (43 : Int), (4 : Int), (0 : Int)],
  [(23 : Int), (15 : Int), (95 : Int), (0 : Int), (-17 : Int), (11 : Int), (-25 : Int), (-1 : Int), (95 : Int), (6 : Int), (2066 : Int), (35 : Int), (-25 : Int), (6 : Int), (-24 : Int), (0 : Int)],
  [(1 : Int), (7 : Int), (3 : Int), (93 : Int), (10 : Int), (6 : Int), (0 : Int), (-35 : Int), (65 : Int), (43 : Int), (35 : Int), (2194 : Int), (0 : Int), (0 : Int), (0 : Int), (-28 : Int)],
  [(-43 : Int), (0 : Int), (-27 : Int), (1 : Int), (37 : Int), (0 : Int), (1 : Int), (0 : Int), (37 : Int), (3 : Int), (-25 : Int), (0 : Int), (1875 : Int), (93 : Int), (57 : Int), (-18 : Int)],
  [(1 : Int), (65 : Int), (10 : Int), (0 : Int), (3 : Int), (35 : Int), (0 : Int), (0 : Int), (7 : Int), (43 : Int), (6 : Int), (0 : Int), (93 : Int), (2194 : Int), (-35 : Int), (-28 : Int)],
  [(8 : Int), (4 : Int), (-14 : Int), (0 : Int), (3 : Int), (-1 : Int), (57 : Int), (0 : Int), (-14 : Int), (4 : Int), (-24 : Int), (0 : Int), (57 : Int), (-35 : Int), (1997 : Int), (55 : Int)],
  [(-1 : Int), (-1 : Int), (-1 : Int), (-18 : Int), (-1 : Int), (0 : Int), (0 : Int), (55 : Int), (-1 : Int), (0 : Int), (0 : Int), (-28 : Int), (-18 : Int), (-28 : Int), (55 : Int), (2162 : Int)]
]
def H1_int : List (List Int) := [
  [(1485 : Int), (101 : Int), (101 : Int), (56 : Int), (101 : Int), (-21 : Int), (56 : Int), (-9 : Int), (101 : Int), (9 : Int), (-21 : Int), (2 : Int), (56 : Int), (2 : Int), (-9 : Int), (0 : Int)],
  [(101 : Int), (1765 : Int), (5 : Int), (38 : Int), (-13 : Int), (86 : Int), (-27 : Int), (-15 : Int), (11 : Int), (122 : Int), (7 : Int), (3 : Int), (1 : Int), (61 : Int), (3 : Int), (0 : Int)],
  [(101 : Int), (5 : Int), (1765 : Int), (38 : Int), (5 : Int), (-26 : Int), (38 : Int), (2 : Int), (-13 : Int), (3 : Int), (86 : Int), (-1 : Int), (-27 : Int), (7 : Int), (-15 : Int), (0 : Int)],
  [(56 : Int), (38 : Int), (38 : Int), (1874 : Int), (-27 : Int), (-26 : Int), (0 : Int), (57 : Int), (1 : Int), (2 : Int), (-1 : Int), (93 : Int), (0 : Int), (0 : Int), (0 : Int), (-18 : Int)],
  [(101 : Int), (-13 : Int), (5 : Int), (-27 : Int), (1765 : Int), (86 : Int), (38 : Int), (-15 : Int), (5 : Int), (3 : Int), (-26 : Int), (7 : Int), (38 : Int), (-1 : Int), (2 : Int), (0 : Int)],
  [(-21 : Int), (86 : Int), (-26 : Int), (-26 : Int), (86 : Int), (2069 : Int), (-26 : Int), (-23 : Int), (7 : Int), (11 : Int), (14 : Int), (8 : Int), (-1 : Int), (36 : Int), (-1 : Int), (0 : Int)],
  [(56 : Int), (-27 : Int), (38 : Int), (0 : Int), (38 : Int), (-26 : Int), (1874 : Int), (57 : Int), (-27 : Int), (11 : Int), (-26 : Int), (0 : Int), (0 : Int), (0 : Int), (57 : Int), (0 : Int)],
  [(-9 : Int), (-15 : Int), (2 : Int), (57 : Int), (-15 : Int), (-23 : Int), (57 : Int), (1997 : Int), (3 : Int), (4 : Int), (-1 : Int), (-35 : Int), (0 : Int), (0 : Int), (0 : Int), (55 : Int)],
  [(101 : Int), (11 : Int), (-13 : Int), (1 : Int), (5 : Int), (7 : Int), (-27 : Int), (3 : Int), (1765 : Int), (122 : Int), (86 : Int), (61 : Int), (38 : Int), (3 : Int), (-15 : Int), (0 : Int)],
  [(9 : Int), (122 : Int), (3 : Int), (2 : Int), (3 : Int), (11 : Int), (11 : Int), (4 : Int), (122 : Int), (2074 : Int), (11 : Int), (45 : Int), (2 : Int), (45 : Int), (4 : Int), (0 : Int)],
  [(-21 : Int), (7 : Int), (86 : Int), (-1 : Int), (-26 : Int), (14 : Int), (-26 : Int), (-1 : Int), (86 : Int), (11 : Int), (2069 : Int), (36 : Int), (-26 : Int), (8 : Int), (-23 : Int), (0 : Int)],
  [(2 : Int), (3 : Int), (-1 : Int), (93 : Int), (7 : Int), (8 : Int), (0 : Int), (-35 : Int), (61 : Int), (45 : Int), (36 : Int), (2194 : Int), (0 : Int), (0 : Int), (0 : Int), (-28 : Int)],
  [(56 : Int), (1 : Int), (-27 : Int), (0 : Int), (38 : Int), (-1 : Int), (0 : Int), (0 : Int), (38 : Int), (2 : Int), (-26 : Int), (0 : Int), (1874 : Int), (93 : Int), (57 : Int), (-18 : Int)],
  [(2 : Int), (61 : Int), (7 : Int), (0 : Int), (-1 : Int), (36 : Int), (0 : Int), (0 : Int), (3 : Int), (45 : Int), (8 : Int), (0 : Int), (93 : Int), (2194 : Int), (-35 : Int), (-28 : Int)],
  [(-9 : Int), (3 : Int), (-15 : Int), (0 : Int), (2 : Int), (-1 : Int), (57 : Int), (0 : Int), (-15 : Int), (4 : Int), (-23 : Int), (0 : Int), (57 : Int), (-35 : Int), (1997 : Int), (55 : Int)],
  [(0 : Int), (0 : Int), (0 : Int), (-18 : Int), (0 : Int), (0 : Int), (0 : Int), (55 : Int), (0 : Int), (0 : Int), (0 : Int), (-28 : Int), (-18 : Int), (-28 : Int), (55 : Int), (2162 : Int)]
]
def d_vec : List Int := [(100 : Int), (68 : Int), (59 : Int), (27 : Int), (59 : Int), (28 : Int), (32 : Int), (13 : Int), (68 : Int), (34 : Int), (28 : Int), (14 : Int), (27 : Int), (14 : Int), (13 : Int), (5 : Int)]
def v_vec : List Int := [(86 : Int), (-25 : Int), (-22 : Int), (-7 : Int), (-22 : Int), (7 : Int), (-9 : Int), (2 : Int), (-25 : Int), (7 : Int), (7 : Int), (2 : Int), (-7 : Int), (2 : Int), (2 : Int), (0 : Int)]

def absInt (x : Int) : Int := if x < 0 then -x else x
def row_margin (i : Nat) : Int :=
  let diag := matGet H2_int i i - 1370
  let d_i := d_vec.getD i 0
  (List.range 16).foldl (fun acc j =>
    if j = i then acc else acc - absInt (matGet H2_int i j) * (d_vec.getD j 0)) (d_i * diag)
def check_d_pos : Bool := d_vec.all (fun x => decide (x > 0))
def check_diag_pos : Bool := (List.range 16).all fun i => decide (matGet H2_int i i - 1370 > 0)
def check_diag_dom : Bool := (List.range 16).all fun i => decide (row_margin i > 0)

def dotRow (M : List (List Int)) (x : List Int) (i : Nat) : Int :=
  (List.range 16).foldl (fun acc k => acc + matGet M i k * (x.getD k 0)) 0
def sw1_q : Int :=
  (List.range 16).foldl (fun acc i =>
    let u := dotRow H1_int v_vec i
    acc + u * u - 1370 * (v_vec.getD i 0) * u) 0
def check_sw1_negative : Bool := decide (sw1_q < 0)
def check_threshold_pos : Bool := decide (thresholdQ.num > 0 && thresholdQ.den > 0)

theorem cert_threshold_positive : check_threshold_pos = true := by decide
theorem cert_sw2_d_pos : check_d_pos = true := by decide
theorem cert_sw2_diag_pos : check_diag_pos = true := by decide
theorem cert_sw2_diag_dom : check_diag_dom = true := by decide
theorem cert_sw2_local_knabe_positive : check_diag_dom = true ∧ check_d_pos = true ∧ check_diag_pos = true := by decide
theorem cert_sw1_local_knabe_negative : check_sw1_negative = true := by decide

#print axioms cert_threshold_positive
#print axioms cert_sw2_local_knabe_positive
#print axioms cert_sw1_local_knabe_negative

end LatticeGate.SU2_LocalSW2_GapCert
