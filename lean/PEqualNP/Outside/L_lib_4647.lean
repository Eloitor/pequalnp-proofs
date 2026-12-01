import Mathlib

theorem PEqualNP.Outside.L_lib_4647.ann {n k : Nat} (R : Finset (Fin n → Bool)) (c : (Fin n → Bool) → ZMod k)
    (x : Fin n → Bool) (u : ZMod k) (w : Fin n → ZMod k)
    (hR : ∀ p ∈ R, u + ∑ i, w i * (if p i = true then (1 : ZMod k) else 0) = 0)
    (h1 : (∑ p ∈ R, c p) = 1)
    (h2 : ∀ i, (∑ p ∈ R, c p * (if p i = true then (1 : ZMod k) else 0)) = (if x i = true then 1 else 0)) :
    u + ∑ i, w i * (if x i = true then (1 : ZMod k) else 0) = 0 := by
  have h0 : ∑ p ∈ R, c p * (u + ∑ i, w i * (if p i = true then (1 : ZMod k) else 0)) = 0 :=
    Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])
  refine Eq.trans ?_ h0
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, h1, one_mul]
  congr 1
  simp only [← h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

theorem PEqualNP.Outside.L_lib_4647.self {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hx : x ∈ R) :
    ∃ c : (Fin n → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * (if p i = true then (1 : ZMod k) else 0)) = (if x i = true then 1 else 0) := by
  refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
  · rw [Finset.sum_ite_eq' R x]
    simp [hx]
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' R x]
    simp [hx]

theorem PEqualNP.Outside.L_lib_4647 :
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 5 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
      @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 5 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
    rel = hull 4 rel := by
  dsimp only
  refine Eq.symm ?_
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, h1, h2⟩
    clear h2 h1 c
    revert x
    decide +kernel
  · intro hx
    exact PEqualNP.Outside.L_lib_4647.self _ x (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx)
