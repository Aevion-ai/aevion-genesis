/-!
  Standard-axiom Lean 4.34.1 Q-representation LDL^T PSD certificate (n = 4).
  Converted from LatticeGate_SU2_P2_J0p5_G3p0.lean (source SHA-256: 3948f71347e1cfec43b7deeaa50e5e2223bdb51258c32fd981ff2a26313d0cef).
  Uses transparent integer-pair Q arithmetic so kernel `decide` reduces with only [propext].
-/

namespace LatticeGate.SU2_P2_J0p5_G3p0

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
  [⟨1999, 87331⟩, ⟨(-161), 87543⟩, ⟨(-161), 87543⟩, ⟨1511, 63313⟩],
  [⟨(-161), 87543⟩, ⟨2307, 48914⟩, ⟨2268, 92879⟩, ⟨(-31309), 94425⟩],
  [⟨(-161), 87543⟩, ⟨2268, 92879⟩, ⟨2307, 48914⟩, ⟨(-31309), 94425⟩],
  [⟨1511, 63313⟩, ⟨(-31309), 94425⟩, ⟨(-31309), 94425⟩, ⟨448590, 94763⟩]
]

def L_list : List (List Q) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨(-14060291), 174998457⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨(-14060291), 174998457⟩, ⟨1689257683797185657246, 3272336992130222048297⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨131957141, 126562687⟩, ⟨(-492278495732550348861010896), 70210024124471248187609525⟩, ⟨(-45722334405143543851861831009584), 9887350140992322068821358609525⟩, ⟨1, 1⟩]
]

def D_list : List Q := [⟨1999, 87331⟩, ⟨35232259091185543, 749357095603180014⟩, ⟨512705894639085758438923056243, 14866499887786764378713431259582⟩, ⟨3099522768429004812311948540338565622682740849, 1867141992625077765216158194274433389670063125⟩]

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

end LatticeGate.SU2_P2_J0p5_G3p0
