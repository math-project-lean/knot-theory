import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatBoundaryScalarSquareHasItsActualFullL2Graph

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBoundaryModelsSupplyTheirActualSelfAdjointHessians

universe u

private def recordBoundary (label : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn ("B1111:" ++ label ++ ":NOT_PASS")
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem exists_common_natural_threshold (c : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → c < (n : ℝ) := by
  let N := Nat.ceil c + 1
  refine ⟨N, Nat.zero_lt_succ _, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    _ < (N : ℝ) := by
      change (Nat.ceil c : ℝ) < ((Nat.ceil c + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one]
      exact lt_add_of_pos_right _ zero_lt_one
    _ ≤ (n : ℝ) := hNn

run_cmd recordBoundary "COMMON_CEILING_THRESHOLD_PROVED"

theorem the_same_original_boundary_models_supply_their_native_self_adjoint_hessians :
∀ (a b omega : ℝ),
  0 < a → a < b → b < 1 / 2 → omega ∈ Icc a b →
  ∃ N : ℕ, 0 < N ∧
    ∀ (ν : ℕ), N ≤ ν → ∀ (ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) →
    ∀ {K : Representative} {disk : ImmersedDisk K} (S : ASDSetup.Raw.{u} disk ν omega),
      ASDReference.BoundaryNormalForm ν ell S.boundary →
      ∀ e : Bool,
        let Kb := ASDGeometry.endKnot (K := K) e;
        let A := S.boundary e;
        (∃ (r : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ),
          0 < r ∧ r ≤ innerRadius Kb ∧
          ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
            (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2) ∧
          NativeCollarNormalForm Kb A.val omega beta r) ∧
        ∀ (z₀ : Circle) (hν : 0 < (ν : ℝ)),
          let Hmin := minimalHessian Kb hν z₀ A.val A.property.1 A.property.2;
          let Hmax := maximalHessian Kb hν z₀ A.val A.property.1 A.property.2;
          Hmin.adjoint = Hmin ∧ Hmax = Hmin := by
  intro a b omega ha hab hb hmem
  obtain ⟨N, hN, hthreshold⟩ :=
    exists_common_natural_threshold (max (1 / (b - a)) (1 / boundaryGap a b))
  refine ⟨N, hN, ?_⟩
  intro ν hνN ell hCompat K disk S hNormal e Kb A
  have hlarge : max (1 / (b - a)) (1 / boundaryGap a b) < (ν : ℝ) := hthreshold ν hνN
  have hn : ν ≠ 0 := (hN.trans_le hνN).ne'
  have hNormalAtEnd : KnotHolonomy.FullContracts20261013.BoundaryModel.NormalForm Kb ν ell A :=
    hNormal e
  obtain ⟨r, hr, hrInner, longitude, hSmooth, hConst, hFrame⟩ := hNormalAtEnd
  let beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
    fun s => (longitude (s, 0) * tubeLongitudinalSpeed Kb s) • tubeLongitudeForm s
  obtain ⟨hBeta, _, hCollar⟩ :=
    NativeBoundaryNormalFormDescentAndHessian.the_same_regular_boundary_coefficients_descend_to_the_original_collar
      Kb ν ell hn omega hCompat A r hr hrInner longitude hSmooth hConst hFrame
  refine ⟨⟨r, beta, hr, hrInner, hBeta, hCollar⟩, ?_⟩
  intro z₀ hν Hmin Hmax
  exact ⟨native_collared_minimal_adjoint_eq_self_of_integer_threshold Kb hν z₀ ha hab hb hlarge
      A.val A.property.1 A.property.2 hmem beta hBeta r hr hCollar,
    native_collared_maximal_eq_minimal_of_integer_threshold Kb hν z₀ ha hab hb hlarge
      A.val A.property.1 A.property.2 hmem beta hBeta r hr hCollar⟩

run_cmd recordBoundary "SAME_NATIVE_COLLAR_AND_HESSIANS_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBoundaryModelsSupplyTheirActualSelfAdjointHessians
