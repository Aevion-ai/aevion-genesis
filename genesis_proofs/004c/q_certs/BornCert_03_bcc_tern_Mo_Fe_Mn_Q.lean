/-!
  Standard-axiom Lean 4.34.1 Q-representation LDL^T PSD certificate (n = 6).
  Converted from BornCert_03_bcc_tern_Mo_Fe_Mn.lean (source SHA-256: 376ae2909145508e70dcf1a3c9f09ec948978503614c0ce010f9023d4ede90e1).
  Uses transparent integer-pair Q arithmetic so kernel `decide` reduces with only [propext].
-/

namespace BornCert.bcc_tern_Mo_Fe_Mn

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
  [⟨2014705, 6536⟩, ⟨1982065, 7599⟩, ⟨1982065, 7599⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1982065, 7599⟩, ⟨1543359, 5105⟩, ⟨2426992, 9403⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨1982065, 7599⟩, ⟨2426992, 9403⟩, ⟨1543359, 5105⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨581161, 7444⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨178049, 2198⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨178049, 2198⟩]
]

def L_list : List (List Q) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨2590955368, 3061948659⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨2590955368, 3061948659⟩, ⟨41769504330057716472760, 91153217094476255768857⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩]
]

def D_list : List Q := [⟨2014705, 6536⟩, ⟨9694056906782543419, 118781852823977805⟩, ⟨282116581899692124509393985885989, 4375565440232433989437240903955⟩, ⟨581161, 7444⟩, ⟨178049, 2198⟩, ⟨178049, 2198⟩]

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

end BornCert.bcc_tern_Mo_Fe_Mn
