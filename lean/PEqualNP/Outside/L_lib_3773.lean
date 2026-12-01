import Mathlib

theorem PEqualNP.Outside.L_lib_3773 :
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel := by
  intro rel bit InHull hull
  have h : rel = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    simp [rel] at hp
  rw [h]
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  simp only [hull, Finset.mem_filter, InHull] at hx
  obtain ⟨_, c, h1, _⟩ := hx
  simp at h1
  exact absurd h1 (by decide)
