/-!
  Standard-axiom Lean 4.34.1 Q-representation LDL^T PSD certificate (n = 4).
  Converted from LatticeGate_SU2_P2_J0p5_G2p0.lean (source SHA-256: 904205f59e8d73e4eebb7f1cc8d48edea66d03973bd2f20e403f0ca55cb31126).
  Uses transparent integer-pair Q arithmetic so kernel `decide` reduces with only [propext].
-/

namespace LatticeGate.SU2_P2_J0p5_G2p0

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
  [⟨758, 41963⟩, ⟨(-574), 43907⟩, ⟨(-574), 43907⟩, ⟨6829, 88395⟩],
  [⟨(-574), 43907⟩, ⟨7409, 78167⟩, ⟨6089, 77102⟩, ⟨(-44293), 90863⟩],
  [⟨(-574), 43907⟩, ⟨6089, 77102⟩, ⟨7409, 78167⟩, ⟨(-44293), 90863⟩],
  [⟨6829, 88395⟩, ⟨(-44293), 90863⟩, ⟨(-44293), 90863⟩, ⟨11623, 3680⟩]
]

def L_list : List (List Q) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨(-12043381), 16640753⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨(-12043381), 16640753⟩, ⟨102031443354025302459, 125239145937629637194⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨286565327, 67003410⟩, ⟨(-2385097865985958122502424), 471555036612176588276895⟩, ⟨(-183895815663249343161181895248), 65978307737610418687501272105⟩, ⟨1, 1⟩]
]

def D_list : List Q := [⟨758, 41963⟩, ⟨4872992111915241, 57112370079247157⟩, ⟨21656581499366351909568120315, 754795296647707263468597072596⟩, ⟨1984527080277147220874307700584849818389, 4699110591238442451714991231930901901600⟩]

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

end LatticeGate.SU2_P2_J0p5_G2p0
