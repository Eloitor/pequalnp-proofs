import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_140

def V (i : Fin 6) (a : Fin 3) : ℤ :=
  match i, a with
  | 0, 0 => 1 | 0, _ => 0
  | 1, 1 => 1 | 1, _ => 0
  | 2, 2 => 1 | 2, _ => 0
  | 3, 2 => 0 | 3, _ => 1
  | 4, 1 => 0 | 4, _ => 1
  | 5, 0 => 0 | 5, _ => 1

def W (i : Fin 6) (b c : Fin 3) : ℤ :=
  match i, b, c with
  | 0, 0, 0 => 1 | 0, 1, 0 => -1 | 0, 2, 0 => -1
  | 1, 0, 1 => -1 | 1, 1, 1 => 1 | 1, 2, 1 => -1
  | 2, 0, 2 => -1 | 2, 1, 2 => -1 | 2, 2, 2 => 1
  | 3, 0, 1 => 1 | 3, 1, 0 => 1
  | 4, 0, 2 => 1 | 4, 2, 0 => 1
  | 5, 1, 2 => 1 | 5, 2, 1 => 1
  | _, _, _ => 0

def U (i : Fin 6) (b d : Fin 3) : ℤ := if W i b d = 0 then 0 else 1

lemma key : ∀ a b c d : Fin 3,
    ∑ i : Fin 6, V i a * W i b c * U i b d = if a = b ∧ c = d then 1 else 0 := by
  decide +kernel

end PEqualNP.Outside.L_gct_140

theorem PEqualNP.Outside.L_gct_140 :
    ∀ (F : Type) [Field F], PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) := by
  intro F _
  refine ⟨fun i a b c d => ((PEqualNP.Outside.L_gct_140.V i a : ℤ) : F) *
    ((PEqualNP.Outside.L_gct_140.W i b c : ℤ) : F) *
    ((PEqualNP.Outside.L_gct_140.U i b d : ℤ) : F), ?_, ?_⟩
  · intro i
    exact ⟨fun a => ((PEqualNP.Outside.L_gct_140.V i a : ℤ) : F),
      fun b c => ((PEqualNP.Outside.L_gct_140.W i b c : ℤ) : F),
      fun b d => ((PEqualNP.Outside.L_gct_140.U i b d : ℤ) : F), fun a b c d => rfl⟩
  · intro a b c d
    have h := PEqualNP.Outside.L_gct_140.key a b c d
    have h2 := congrArg (fun z : ℤ => (z : F)) h
    simp only [Int.cast_sum, Int.cast_mul] at h2
    unfold PEqualNP.RiffleRank.pairId
    show _ = ∑ i, _
    rw [h2]
    split_ifs <;> simp
