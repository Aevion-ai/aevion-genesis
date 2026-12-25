/-!
  Standard-axiom Lean 4.34.1 Q-representation LDL^T PSD certificate (n = 6).
  Converted from BornCert_04_bcc_tern_Mo_Cr_Ni.lean (source SHA-256: 0e10c6ac67c5c5cfde8e44870e5f51650638bcde536629ca75c9109a9e7e08c7).
  Uses transparent integer-pair Q arithmetic so kernel `decide` reduces with only [propext].
-/

namespace BornCert.bcc_tern_Mo_Cr_Ni

structure Q where
  num : Int
  den : Nat
deriving DecidableEq

def qzero : Q := ⟨0, 1⟩

def qadd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

def qmul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den⟩

def qeq (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

instance (a b : Q) : Decidable (qeq a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

def qpos (a : Q) : Prop :=
  0 < a.num ∧ 0 < a.den

instance (a : Q) : Decidable (qpos a) :=
  inferInstanceAs (Decidable (0 < a.num ∧ 0 < a.den))

abbrev Mat (n : Nat) := Fin n → Fin n → Q

def listToMat {n : Nat} (xs : List (List Q)) : Mat n :=
  fun i j => ((xs.getD i.val []).getD j.val qzero)

def M_list : List (List Q) := [
  [⟨2365351, 8321⟩, ⟨575875, 2194⟩, ⟨575875, 2194⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨575875, 2194⟩, ⟨281799, 967⟩, ⟨2648787, 9925⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨575875, 2194⟩, ⟨2648787, 9925⟩, ⟨281799, 967⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨224749, 4196⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨195951, 3179⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨195951, 3179⟩]
]

def L_list : List (List Q) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨4791855875, 5189580094⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨4791855875, 5189580094⟩, ⟨2679353650387499485969, 5360492253517281700825⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩]
]

def D_list : List Q := [⟨2365351, 8321⟩, ⟨540099975165469189, 11010202748270212⟩, ⟨1893207203592601643923812124524, 51447190390825773191625416875⟩, ⟨224749, 4196⟩, ⟨195951, 3179⟩, ⟨195951, 3179⟩]

def M_mat : Mat 6 := listToMat M_list
def L_mat : Mat 6 := listToMat L_list
def D_vec : Fin 6 → Q := fun i => D_list.getD i.val qzero

def recon (i j : Fin 6) : Q :=
  (List.finRange 6).foldl (fun acc k => qadd acc (qmul (qmul (L_mat i k) (D_vec k)) (L_mat j k))) qzero

theorem ldlt_exact : ∀ i j : Fin 6, qeq (recon i j) (M_mat i j) := by
  decide

theorem diag_pos : ∀ i : Fin 6, qpos (D_vec i) := by
  decide

#print axioms ldlt_exact
#print axioms diag_pos

end BornCert.bcc_tern_Mo_Cr_Ni
