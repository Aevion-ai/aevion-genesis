-- Lane 2 kernel-checked falsification certificate for span-only survival-radius lower bound.
-- Transparent integer-pair rationals; zero sorry; standard axioms only.
-- Authority: NONE; Promotion: HOLD.

structure Q where
  n : Int
  d : Int
  deriving DecidableEq, Repr

def qadd (a b : Q) : Q := ⟨a.n * b.d + b.n * a.d, a.d * b.d⟩
def qsub (a b : Q) : Q := ⟨a.n * b.d - b.n * a.d, a.d * b.d⟩
def qle (a b : Q) : Bool := decide (a.n * b.d <= b.n * a.d)
def qmax (a b : Q) : Q := if qle a b then b else a
def qmin (a b : Q) : Q := if qle a b then a else b
def span2 (a b : Q) : Q := qsub (qmax a b) (qmin a b)

-- Instance 1: n=2, C=[[0,10],[10,0]], identity matching, u=(0,10), v=(0,-10).
-- Matched tightness holds; unmatched slack C21-u2-v1 = 0 so survival radius = 0,
-- while dual span = (10-0)+(0-(-10)) = 20.  Thus no strictly positive span-only
-- lower bound rho >= f(span) can hold for all feasible dual certificates.
def u1 : Q := ⟨0, 1⟩
def u2 : Q := ⟨10, 1⟩
def v1 : Q := ⟨0, 1⟩
def v2 : Q := ⟨-10, 1⟩
def C11 : Q := ⟨0, 1⟩
def C12 : Q := ⟨10, 1⟩
def C21 : Q := ⟨10, 1⟩
def C22 : Q := ⟨0, 1⟩

theorem zero_radius_positive_span :
    qadd u1 v1 = C11 ∧ qadd u2 v2 = C22 ∧
    qsub C12 (qadd u1 v2) = ⟨20, 1⟩ ∧ qsub C21 (qadd u2 v1) = ⟨0, 1⟩ ∧
    span2 u1 u2 = ⟨10, 1⟩ ∧ span2 v1 v2 = ⟨10, 1⟩ ∧
    qadd (span2 u1 u2) (span2 v1 v2) = ⟨20, 1⟩ := by
  decide

-- Instance 2: same C with u=(0,0), v=(0,0).
-- Dual span = 0 while both unmatched slacks = 10, survival radius = 5.
-- Thus span alone also cannot upper-bound or determine survival radius.
def z : Q := ⟨0, 1⟩
theorem positive_radius_zero_span :
    qadd z z = z ∧
    qsub C12 (qadd z z) = ⟨10, 1⟩ ∧ qsub C21 (qadd z z) = ⟨10, 1⟩ ∧
    span2 z z = ⟨0, 1⟩ ∧ span2 z z = ⟨0, 1⟩ ∧
    qadd (span2 z z) (span2 z z) = ⟨0, 1⟩ := by
  decide

#print axioms zero_radius_positive_span
#print axioms positive_radius_zero_span
