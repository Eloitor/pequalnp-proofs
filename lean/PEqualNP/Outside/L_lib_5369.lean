import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5369

def cubes : Finset (Fin 6 → Fin 3) := {
  ![1, 1, 1, 2, 0, 0],
  ![2, 1, 2, 1, 0, 0],
  ![0, 2, 1, 1, 1, 1],
  ![0, 1, 0, 2, 2, 0],
  ![1, 0, 1, 1, 2, 0],
  ![0, 2, 1, 0, 1, 0],
  ![0, 2, 0, 1, 2, 0],
  ![1, 0, 1, 0, 2, 1],
  ![0, 1, 1, 2, 0, 1],
  ![0, 2, 0, 1, 0, 2],
  ![2, 0, 0, 0, 1, 1],
  ![1, 1, 2, 2, 1, 1],
  ![1, 0, 0, 1, 1, 2],
  ![0, 0, 2, 0, 0, 2],
  ![0, 0, 2, 2, 0, 0]}

set_option maxHeartbeats 0 in
lemma size : cubes.card ≤ 15 := by decide

set_option maxHeartbeats 0 in
lemma check : ∀ x : Fin 6 → Bool,
    (Nat.testBit ((659881365 : Nat) + (3668657521 : Nat) * 4294967296)
      (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
    ∃ cube ∈ cubes, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5369

theorem PEqualNP.Outside.L_lib_5369 :
  let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
  ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool,
    (Nat.testBit ((659881365 : Nat) + (3668657521 : Nat) * 4294967296) (code x) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  exact ⟨PEqualNP.Outside.L_lib_5369.cubes, PEqualNP.Outside.L_lib_5369.size, PEqualNP.Outside.L_lib_5369.check⟩
