import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace PEqualNP.Outside.L_gct_166

lemma solve (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ)
    (hq : 1 ≤ q) (hc : ∀ j, MvPolynomial.constantCoeff (g j) = 1)
    (hs : ∑ j, g j = MvPolynomial.C (q : ℂ)) :
    ∃ s : Finset (MvPolynomial (Fin d) ℂ),
      Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧
      s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := by
  classical
  let P := MvPolynomial (Fin d) ℂ
  let V : Submodule ℂ P := Submodule.span ℂ (Set.range g)
  let W : Submodule ℂ P := Submodule.span ℂ (Set.range fun j => g j - 1)
  have : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range g)
  have : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hone : (1 : P) ∈ V := by
    have hsum : (∑ j, g j) ∈ V := V.sum_mem fun j _ => Submodule.subset_span ⟨j, rfl⟩
    rw [hs] at hsum
    have hh := V.smul_mem (q : ℂ)⁻¹ hsum
    rw [MvPolynomial.smul_eq_C_mul] at hh
    rw [← map_mul, inv_mul_cancel₀ hq0, map_one] at hh
    exact hh
  have hwv : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    exact V.sub_mem (Submodule.subset_span ⟨j, rfl⟩) hone
  let c : P →ₗ[ℂ] ℂ := {
    toFun := MvPolynomial.constantCoeff
    map_add' := by intros; simp
    map_smul' := by intros a x; simpa only [smul_eq_mul, RingHom.id_apply] using MvPolynomial.constantCoeff_smul a x }
  have hwc : W ≤ LinearMap.ker c := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    change MvPolynomial.constantCoeff (g j - 1) = 0
    simp [hc j]
  have hnot : (1 : P) ∉ W := by
    intro h
    have hh := hwc h
    change MvPolynomial.constantCoeff (1 : P) = 0 at hh
    simp at hh
  have hlt : W < V := lt_of_le_of_ne hwv (by intro h; exact hnot (h ▸ hone))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨s, hsub, hcard, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range fun j => g j - 1)
  change s.card = Module.finrank ℂ W at hcard
  refine ⟨s, ?_, ?_⟩
  swap
  · change s.card + 1 ≤ Module.finrank ℂ V
    omega
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    exact Ideal.subset_span (hsub hx)
  · apply Ideal.span_le.mpr
    intro x hx
    have hxW : x ∈ W := Submodule.subset_span hx
    have hxS : x ∈ Submodule.span ℂ (s : Set P) := by rw [hspan]; exact hxW
    exact Submodule.span_le_restrictScalars ℂ P (s : Set P) hxS

end PEqualNP.Outside.L_gct_166

theorem PEqualNP.Outside.L_gct_166 :
    ∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q →
    (∀ j, MvPolynomial.constantCoeff (g j) = 1) →
    ∑ j, g j = MvPolynomial.C (q : ℂ) →
    ∃ s : Finset (MvPolynomial (Fin d) ℂ),
      Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧
      s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := by
  exact PEqualNP.Outside.L_gct_166.solve
