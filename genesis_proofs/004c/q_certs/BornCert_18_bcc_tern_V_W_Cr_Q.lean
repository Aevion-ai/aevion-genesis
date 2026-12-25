/-!
  Standard-axiom Lean 4.34.1 Q-representation LDL^T PSD certificate (n = 6).
  Converted from BornCert_18_bcc_tern_V_W_Cr.lean (source SHA-256: c5562424c5223ec172445867f9b66876a2d98bb0405323f1636fb38e4b797d5a).
  Uses transparent integer-pair Q arithmetic so kernel `decide` reduces with only [propext].
-/

namespace BornCert.bcc_tern_V_W_Cr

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
  [⟨1552535, 5383⟩, ⟨776837, 3368⟩, ⟨776837, 3368⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨776837, 3368⟩, ⟨2842902, 9739⟩, ⟨2105831, 9312⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨776837, 3368⟩, ⟨2105831, 9312⟩, ⟨2842902, 9739⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨200093, 8157⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨237611, 7786⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨237611, 7786⟩]
]

def L_list : List (List Q) := [
  [⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨4181713571, 5228937880⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨4181713571, 5228937880⟩, ⟨2080432534830103644407, 5362922927252108933457⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩],
  [⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩]
]

def D_list : List Q := [⟨1552535, 5383⟩, ⟨18429288409801061627, 171514140412861760⟩, ⟨5549407914129006311062208948395, 60795145436223648283019509572⟩, ⟨200093, 8157⟩, ⟨237611, 7786⟩, ⟨237611, 7786⟩]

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

end BornCert.bcc_tern_V_W_Cr
