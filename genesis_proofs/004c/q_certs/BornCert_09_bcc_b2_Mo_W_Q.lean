/-!
  Standard-axiom Lean 4.34.1 Q-representation LDL^T PSD certificate (n = 6).
  Converted from BornCert_09_bcc_b2_Mo_W.lean (source SHA-256: 4748914bf595ae5212e1a88fa562a997aad6dbc17e1e3df045121a0552be12a5).
  Uses transparent integer-pair Q arithmetic so kernel `decide` reduces with only [propext].
-/

namespace BornCert.bcc_b2_Mo_W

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
  [⟨3111141, 9434⟩, ⟨1826075, 7818⟩, ⟨1826075, 7818⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1826075, 7818⟩, ⟨3111141, 9434⟩, ⟨1826075, 7818⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1826075, 7818⟩, ⟨1826075, 7818⟩, ⟨3111141, 9434⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨103807, 2053⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨103807, 2053⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨103807, 2053⟩]
]

def L_list : List (List Q) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨8613595775, 12161450169⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨8613595775, 12161450169⟩, ⟨8613595775, 20775045944⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩]
]

def D_list : List Q := [⟨3111141, 9434⟩, ⟨36853419018986138968, 224241975787999257⟩, ⟨52133310828222931643, 383065940725067832⟩, ⟨103807, 2053⟩, ⟨103807, 2053⟩, ⟨103807, 2053⟩]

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

end BornCert.bcc_b2_Mo_W
