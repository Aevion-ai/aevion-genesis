/-!
  Standard-axiom Lean 4.34.1 Q-representation LDL^T PSD certificate (n = 4).
  Converted from LatticeGate_SU2_P2_J0p5_G1p5.lean (source SHA-256: d3b0af2b61af8ccb69eacdc7ba58e39fedf3014b00267a9905ad6fce3454567f).
  Uses transparent integer-pair Q arithmetic so kernel `decide` reduces with only [propext].
-/

namespace LatticeGate.SU2_P2_J0p5_G1p5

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
  [⟨1213, 45428⟩, ⟨(-1601), 33929⟩, ⟨(-1601), 33929⟩, ⟨7225, 43477⟩],
  [⟨(-1601), 33929⟩, ⟨11827, 64768⟩, ⟨13484, 79537⟩, ⟨(-39056), 62873⟩],
  [⟨(-1601), 33929⟩, ⟨13484, 79537⟩, ⟨11827, 64768⟩, ⟨(-39056), 62873⟩],
  [⟨7225, 43477⟩, ⟨(-39056), 62873⟩, ⟨(-39056), 62873⟩, ⟨107731, 45251⟩]
]

def L_list : List (List Q) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨(-72730228), 41155877⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨(-72730228), 41155877⟩, ⟨619660211342683957248, 713709586008242506919⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨328217300, 52737601⟩, ⟨(-11567078386053862442619904), 3504112464106122830822461⟩, ⟨(-920010713591566057098659304448), 520686510018795050201142393901⟩, ⟨1, 1⟩]
]

def D_list : List Q := [⟨1213, 45428⟩, ⟨8973302815145687, 90440594159474944⟩, ⟨89805638605291174023117416629, 3676640971164520658181779266304⟩, ⟨1740017825004891044607419338215373767950057, 9200898075270891434562279177047168304176653⟩]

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

end LatticeGate.SU2_P2_J0p5_G1p5
