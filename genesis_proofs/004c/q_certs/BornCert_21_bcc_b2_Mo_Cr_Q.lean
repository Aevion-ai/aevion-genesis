/-!
  Standard-axiom Lean 4.34.1 Q-representation LDL^T PSD certificate (n = 6).
  Converted from BornCert_21_bcc_b2_Mo_Cr.lean (source SHA-256: 630ce3d5c82dcbd10ad9d4dbfe5dc14fdbd484d19752a447eb3c391cb09c967b).
  Uses transparent integer-pair Q arithmetic so kernel `decide` reduces with only [propext].
-/

namespace BornCert.bcc_b2_Mo_Cr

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
  [⟨365783, 1291⟩, ⟨721687, 3125⟩, ⟨721687, 3125⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨721687, 3125⟩, ⟨365783, 1291⟩, ⟨721687, 3125⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨721687, 3125⟩, ⟨721687, 3125⟩, ⟨365783, 1291⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨13776, 445⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨13776, 445⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨13776, 445⟩]
]

def L_list : List (List Q) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨931697917, 1143071875⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨931697917, 1143071875⟩, ⟨931697917, 2074769792⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩]
]

def D_list : List Q := [⟨365783, 1291⟩, ⟨438552302873876736, 4611580595703125⟩, ⟨317744489625261111, 4185199689800000⟩, ⟨13776, 445⟩, ⟨13776, 445⟩, ⟨13776, 445⟩]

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

end BornCert.bcc_b2_Mo_Cr
