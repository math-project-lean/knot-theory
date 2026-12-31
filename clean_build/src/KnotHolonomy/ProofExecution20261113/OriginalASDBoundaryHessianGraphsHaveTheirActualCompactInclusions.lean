import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBoundaryModelsSupplyTheirActualSelfAdjointHessians
import KnotHolonomy.ProofExecution20261113.NativeDiagonalEndHessianGapAndWeight

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryHessianGraphsHaveTheirActualCompactInclusions

universe u

private def recordBoundary (label : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn ("B1114:" ++ label ++ ":NOT_PASS")
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

section ActualGraph

attribute [local instance]
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
  LieRing.ofAssociativeRing

private theorem native_graph_value_compact_of_actual_collar
    (K : Representative) {ν : ℕ} (hν : 0 < (ν : ℝ)) (z₀ : Circle)
    {a b omega : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2)
    (homega : omega ∈ Icc a b)
    (hlarge : max (1 / (b - a)) (1 / boundaryGap a b) < (ν : ℝ))
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hBeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (r : ℝ) (hr : 0 < r) (hCollar : NativeCollarNormalForm K A omega beta r) :
    IsCompactOperator (nativeGraphValue K hν z₀ A hA hreg) := by
  have hn : ν ≠ 0 := by exact_mod_cast hν.ne'
  have hwidth : 1 < (ν : ℝ) * (b - a) :=
    (div_lt_iff₀ (sub_pos.mpr hab)).mp ((le_max_left _ _).trans_lt hlarge)
  have hgap : 1 < (ν : ℝ) * boundaryGap a b :=
    (div_lt_iff₀ (boundaryGap_pos ha hb)).mp ((le_max_right _ _).trans_lt hlarge)
  obtain ⟨q, ell, hq, hCompat⟩ := integer_interval_compatible_point hν ha hwidth
  let b₀ : Complement K := Classical.choice (complement_nonempty K)
  have hCompactQ : IsCompactOperator (nativeGraphValue K hν z₀ (referenceConnection K (q : ℝ))
      (referenceConnection_mem_su2 K (q : ℝ)) (referenceConnection_contMDiff K (q : ℝ))) :=
    nativeReferenceRationalGraphValue_isCompact K hn ell z₀ b₀ q hCompat
  have hDomReference := native_reference_minimal_domain_eq K hν z₀ ha hb
    homega (show (q : ℝ) ∈ Icc a b from ⟨hq.1.le, hq.2.le⟩) hgap
  have hDomCollar := native_collared_minimal_domain_eq_reference K hν z₀
    A hA hreg omega beta hBeta r hr hCollar
  exact KnotHolonomy.Handoff20261011.NativeGraphCompactDomainTransfer.nativeGraphValue_compact_of_domain_le
    K hν z₀ A hA hreg (referenceConnection K (q : ℝ))
    (referenceConnection_mem_su2 K (q : ℝ)) (referenceConnection_contMDiff K (q : ℝ))
    (hDomReference.trans hDomCollar).symm.le hCompactQ

end ActualGraph

run_cmd recordBoundary "ACTUAL_REFERENCE_COMPACT_TRANSFER_DONE"

set_option maxHeartbeats 1500000 in

theorem the_same_actual_boundary_hessians_are_self_adjoint_with_compact_graph_inclusions :
∀ (a b omega : ℝ),
  0 < a → a < b → b < 1 / 2 → omega ∈ Icc a b →
  ∃ N : ℕ, 0 < N ∧
    ∀ (ν : ℕ), N ≤ ν → ∀ (ell : ℕ), (ν : ℝ) * omega = (ell : ℝ) →
    ∀ {K : Representative} {disk : ImmersedDisk K} (S : ASDSetup.Raw.{u} disk ν omega),
      ASDReference.BoundaryNormalForm ν ell S.boundary →
      ∀ e : Bool,
        let Kb := ASDGeometry.endKnot (K := K) e;
        let A := S.boundary e;
        ∀ (z₀ : Circle) (hν : 0 < (ν : ℝ)),
          let Hmin := minimalHessian Kb hν z₀ A.val A.property.1 A.property.2;
          let Hmax := maximalHessian Kb hν z₀ A.val A.property.1 A.property.2;
          Hmin.adjoint = Hmin ∧ Hmax = Hmin ∧
          IsCompactOperator (nativeGraphValue Kb hν z₀ A.val A.property.1 A.property.2) := by
  intro a b omega ha hab hb hmem
  obtain ⟨N₀, hN₀, hSupply⟩ :=
    OriginalASDPhysicalBoundaryModelsSupplyTheirActualSelfAdjointHessians.the_same_original_boundary_models_supply_their_native_self_adjoint_hessians
      a b omega ha hab hb hmem
  let c := max (1 / (b - a)) (1 / boundaryGap a b)
  let N := max N₀ (Nat.ceil c + 1)
  have hOld : N₀ ≤ N := le_max_left _ _
  have hNum : Nat.ceil c + 1 ≤ N := le_max_right _ _
  refine ⟨N, hN₀.trans_le hOld, ?_⟩
  intro ν hνN ell hCompat K disk S hNormal e Kb A z₀ hν Hmin Hmax
  have hNumν : ((Nat.ceil c + 1 : ℕ) : ℝ) ≤ (ν : ℝ) := by
    exact_mod_cast hNum.trans hνN
  have hlarge : c < (ν : ℝ) := by
    calc
      c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
      _ < ((Nat.ceil c + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact lt_add_of_pos_right _ zero_lt_one
      _ ≤ (ν : ℝ) := hNumν
  obtain ⟨⟨r, beta, hr, _, hBeta, hCollar⟩, hEnd⟩ :=
    hSupply ν (hOld.trans hνN) ell hCompat S hNormal e
  obtain ⟨hAdj, hMax⟩ := hEnd z₀ hν
  exact ⟨hAdj, hMax,
    native_graph_value_compact_of_actual_collar Kb hν z₀ ha hab hb hmem hlarge
      A.val A.property.1 A.property.2 beta hBeta r hr hCollar⟩

run_cmd recordBoundary "SAME_END_GRAPH_INCLUSIONS_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryHessianGraphsHaveTheirActualCompactInclusions
