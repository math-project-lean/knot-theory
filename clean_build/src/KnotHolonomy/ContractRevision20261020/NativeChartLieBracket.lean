import KnotHolonomy.ContractRevision20261020.NativeChartCalculus

/-! The actual manifold Lie bracket of the ORIGINAL native local extensions
vanishes at their common center. This is proved through the actual inverse
chart derivative used in Mathlib's Lie bracket definition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- On the original chart target, Mathlib's inverse-chart pullback equals
the original chartVector, by the two inverse derivative identities. -/
theorem inverse_chart_pullback_eq_chartVector (q : M)
    (X : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) :
    _root_.VectorField.mpullbackWithin 𝓘(ℝ, Model n) (𝓡 n)
      (extChartAt (𝓡 n) q).symm X (Set.range (𝓡 n)) z = chartVector q X z := by
  unfold _root_.VectorField.mpullbackWithin
  apply (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hz).inverse_apply_eq.mpr
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hz
  change X ((extChartAt (𝓡 n) q).symm z) =
    mfderivWithin 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) q).symm
      (Set.range (𝓡 n)) z
      (mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) q)
        ((extChartAt (𝓡 n) q).symm z) (X ((extChartAt (𝓡 n) q).symm z)))
  exact (congrArg (fun L : TangentSpace (𝓡 n) ((extChartAt (𝓡 n) q).symm z)
      →L[ℝ] TangentSpace (𝓡 n) ((extChartAt (𝓡 n) q).symm z) =>
      L (X ((extChartAt (𝓡 n) q).symm z))) hcomp).symm

/-- The same pullback of a native extension is locally constant, hence its
literal Fréchet derivative in the Lie-bracket formula vanishes. -/
theorem inverse_chart_pullback_native_extend_fderiv_zero
    (q : M) (v : TangentSpace (𝓡 n) q) :
    fderiv ℝ
      (_root_.VectorField.mpullbackWithin 𝓘(ℝ, Model n) (𝓡 n)
        (extChartAt (𝓡 n) q).symm (FiberBundle.extend (Model n) v)
        (Set.range (𝓡 n))) ((extChartAt (𝓡 n) q) q) = 0 := by
  have heq :
      _root_.VectorField.mpullbackWithin 𝓘(ℝ, Model n) (𝓡 n)
        (extChartAt (𝓡 n) q).symm (FiberBundle.extend (Model n) v)
        (Set.range (𝓡 n)) =ᶠ[𝓝 ((extChartAt (𝓡 n) q) q)]
      chartVector q (FiberBundle.extend (Model n) v) :=
    Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhds q)
      (fun z hz => inverse_chart_pullback_eq_chartVector q _ z hz)
  exact heq.fderiv_eq.trans (chartVector_native_extend_fderiv_zero q v)

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- The actual manifold bracket vanishes for the actual two native local
extensions used by jetAt, at their very same center. -/
theorem mlieBracket_native_extensions_zero (q : M)
    (v w : TangentSpace (𝓡 n) q) :
    _root_.VectorField.mlieBracket (𝓡 n)
      (FiberBundle.extend (Model n) v) (FiberBundle.extend (Model n) w) q = 0 := by
  have hv := inverse_chart_pullback_native_extend_fderiv_zero q v
  have hw := inverse_chart_pullback_native_extend_fderiv_zero q w
  unfold _root_.VectorField.mlieBracket
  rw [_root_.VectorField.mlieBracketWithin_apply]
  have huniv : (extChartAt (𝓡 n) q).symm ⁻¹' (Set.univ : Set M) ∩
      Set.range (𝓡 n) = Set.univ := by
    simp only [Set.preimage_univ, ModelWithCorners.range_eq_univ, Set.univ_inter]
  rw [huniv, _root_.VectorField.lieBracketWithin_univ, _root_.VectorField.lieBracket,
    hv, hw]
  simp only [ContinuousLinearMap.zero_apply, sub_self, map_zero]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
