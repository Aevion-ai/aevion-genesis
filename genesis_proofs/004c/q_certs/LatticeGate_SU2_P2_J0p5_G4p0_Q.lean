/-!
  Standard-axiom Lean 4.34.1 Q-representation LDL^T PSD certificate (n = 4).
  Converted from LatticeGate_SU2_P2_J0p5_G4p0.lean (source SHA-256: eef2ae2371e5fcb33692a3ff11e9b005209fa86996bacd6013c32f8108283d18).
  Uses transparent integer-pair Q arithmetic so kernel `decide` reduces with only [propext].
-/

namespace LatticeGate.SU2_P2_J0p5_G4p0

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
  [⟨1765, 58592⟩, ⟨(-4), 9059⟩, ⟨(-4), 9059⟩, ⟨779, 76802⟩],
  [⟨(-4), 9059⟩, ⟨3397, 83910⟩, ⟨429, 41330⟩, ⟨(-7247), 29037⟩],
  [⟨(-4), 9059⟩, ⟨429, 41330⟩, ⟨3397, 83910⟩, ⟨(-7247), 29037⟩],
  [⟨779, 76802⟩, ⟨(-7247), 29037⟩, ⟨(-7247), 29037⟩, ⟨135928, 21537⟩]
]

def L_list : List (List Q) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨(-234368), 15989135⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨(-234368), 15989135⟩, ⟨104216229252294195, 406655583776331361⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨22821584, 67777765⟩, ⟨(-225356296877511255449998), 36570791386800397495043⟩, ⟨(-465698787497377009387420867), 94941255307577233758639062⟩, ⟨1, 1⟩]
]

def D_list : List Q := [⟨1765, 58592⟩, ⟨98392350296717, 2430798422280630⟩, ⟨2666766701035629289712236, 70514084326649614642370415⟩, ⟨1467174988931835398179907217728980295473, 379999658090861227239574425803796623013⟩]

def M_mat : Mat 4 := listToMat M_list
def L_mat : Mat 4 := listToMat L_list
def D_vec : Fin 4 → Q := fun i => D_list.getD i.val qzero

def recon (i j : Fin 4) : Q :=
  (List.finRange 4).foldl (fun acc k => qadd acc (qmul (qmul (L_mat i k) (D_vec k)) (L_mat j k))) qzero

theorem ldlt_exact : ∀ i j : Fin 4, qeq (recon i j) (M_mat i j) := by
  decide

theorem diag_pos : ∀ i : Fin 4, qpos (D_vec i) := by
  decide

#print axioms ldlt_exact
#print axioms diag_pos

end LatticeGate.SU2_P2_J0p5_G4p0
