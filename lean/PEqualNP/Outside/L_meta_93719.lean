import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_93719 : ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ → ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 3 → (∃ T : Set ℕ, o n ∈ T ∧ ∀ w ∈ T, (w < 6 → w < n ∨ (3 ≤ w ∧ w < 3 + n)) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ T)) ∧ ∀ u v : Fin 3, u.val < n → v.val < n → (C.wires (PEqualNP.Represents.oneEach u v)).getD (o n) false = xor (decide (u.val = 0)) (decide (v.val = 0)) := by
  refine ⟨⟨[⟨.or, [0,3]⟩, ⟨.or, [1,4]⟩, ⟨.and, [6,7]⟩, ⟨.or, [7,2]⟩, ⟨.or, [9,5]⟩, ⟨.and, [6,10]⟩], 0⟩, fun n => if n = 2 then 8 else 11, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro n h2 h3
    interval_cases n
    · refine ⟨⟨{8,6,7,0,1,3,4}, by simp, ?_⟩, ?_⟩
      · intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · intro u v hu hv
        fin_cases u <;> fin_cases v <;> simp at hu hv ⊢ <;> decide
    · refine ⟨⟨{11,6,10,9,7,2,5,0,3,1,4}, by simp, ?_⟩, ?_⟩
      · intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · intro u v hu hv
        fin_cases u <;> fin_cases v <;> simp at hu hv ⊢ <;> decide
