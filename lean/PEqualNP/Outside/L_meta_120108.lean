import PEqualNP.Defs

-- Circuit found by SAT exact synthesis (kissat) on the one-row-one-column inputs; checked by evaluation (decide).
theorem PEqualNP.Outside.L_meta_120108 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398305 (5 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.not, [9]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
