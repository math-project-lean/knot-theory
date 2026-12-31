import Pro002Resume.OriginalEndSpatialNativeConnection
import Pro002Resume.OriginalEndSpatialSectionDerivative
import Pro002Resume.OriginalEndRankOneFirstJet
import Pro002Resume.OriginalEndSmoothExtendedSlice

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndFirstDerivativeEnergy
open Pro002Resume.OriginalEndRankOneFirstJet
open Pro002Resume.OriginalEndSpatialNativeConnection
open Pro002Resume.OriginalEndSpatialSectionDerivative
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open private bframe raisedEntries cone_divergence_from_actual_spatial_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

namespace Pro002Resume.OriginalEndSpatialDivergenceRow
universe u

/-- The literal boundary Hilbert connection respects germs, directly from
its original derivative-plus-adjoint formula. No smooth frame is selected. -/
private theorem boundary_connection_respects_the_same_section_germ
    (K : Representative) (A : ManifoldConnections.TangentMatrixForm (𝓡 3)
      (M := KnotHolonomy.Family.KnotComplement.Complement K))
    (hA : ∀ p u, A p u ∈ KnotHolonomy.Analysis.SU2AngularConnection.su2)
    (f g : KnotHolonomy.Family.KnotComplement.Complement K → SU2HilbertTrace.HilbertSU2)
    (y : KnotHolonomy.Family.KnotComplement.Complement K)
    (hfg : f =ᶠ[𝓝 y] g) (v : TangentSpace (𝓡 3) y) :
    GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) A hA f y v =
      GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) A hA g y v := by
  rw [GaugeGeometry.hilbertNativeAdjointConnection_apply,
    GaugeGeometry.hilbertNativeAdjointConnection_apply]
  have hd := hfg.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ,SU2HilbertTrace.HilbertSU2))
  simp only [mvfderiv,hd,hfg.self_of_nhds]
  rfl

/-- Every corrected spatial coefficient of the original rank-one first
jet is the literal boundary covariant coefficient. The actual symmetric
Levi-Civita coefficients and their unchanged Gram compatibility are
supplied internally from Raw geometry and retained for contraction/curl. -/
theorem original_spatial_first_jet_has_its_same_corrected_boundary_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime),
      1 < tm.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      let D := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
        (S.boundary side).val (S.boundary side).property.1
      ∀ (α : SphereIntegration.ConeSmoothOneForm Kb SU2HilbertTrace.HilbertSU2),
        (∀ b v, α b v = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0))))) →
        ∀ y : B,
          let V := fun j : Fin 3 => ASDGeometry.endVector S.completion side (y.val,tm)
            (actual_boundary_cylinder_is_off_surface S.completion side (y,tm))
            (bframe Kb z₀ y j,0)
          let R := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
          ∃ Γ : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ,
            (∀ i j k, Γ i j k = Γ j i k) ∧
            (∀ i : Fin 3,
              Matrix.of ((mvfderiv (𝓡 3)
                (SphereIntegration.patchedConeCoordinateGram Kb (ν : ℝ) z₀) y)
                (bframe Kb z₀ y i)) =
                Γ i * SphereIntegration.patchedConeCoordinateGram Kb (ν : ℝ) z₀ y +
                  SphereIntegration.patchedConeCoordinateGram Kb (ν : ℝ) z₀ y *
                    (Γ i).transpose) ∧
            (∀ i j : Fin 3,
              D (fun b => α b (bframe Kb z₀ b j)) y (bframe Kb z₀ y i) -
                  ∑ k : Fin 3, Γ i j k • α y (bframe Kb z₀ y k) =
                R (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                  S.nativeAdjoint.val a 1 (q y) ![V i,V j])) := by
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a ha side z₀ tm ht Kb B q D α hα y V R
  obtain ⟨X,Γ,hSmooth,hLift,hConn,hSym,hMetric⟩ :=
    same_original_two_ends_supply_their_actual_spatial_connection_tests
      S hGeom side z₀ tm ht y
  have hPoint (j : Fin 3) : X j (q y) = V j := hLift.self_of_nhds j
  have hRow (i j : Fin 3) :
      D (fun b => α b (bframe Kb z₀ b j)) y (bframe Kb z₀ y i) -
          ∑ k : Fin 3, Γ i j k • α y (bframe Kb z₀ y k) =
        R (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a 1 (q y) ![V i,V j]) := by
    let σ : ASDAdjoint.Section S.bundle := fun p => a p (fun _ => X j p)
    have hσ : ASDAdjoint.SmoothSection S.bundle S.adjoint σ :=
      original_smooth_one_form_evaluated_on_global_vector S.bundle S.adjoint a ha
        (X j) (hSmooth j)
    let σb : B → SU2HilbertTrace.HilbertSU2 := fun b =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficient S.bundle side (q b) (σ (q b)))
    have hGerm : σb =ᶠ[𝓝 y] (fun b => α b (bframe Kb z₀ b j)) := by
      filter_upwards [hLift] with b hb
      dsimp only [σb,σ]
      rw [hb j]
      exact (hα b (bframe Kb z₀ b j)).symm
    have hBoundary : boundaryCovariantRead S side σ (y.val,tm)
        (actual_boundary_cylinder_is_off_surface S.completion side (y,tm))
        (bframe Kb z₀ y i,0) = D σb y (bframe Kb z₀ y i) := by
      have hn :=
        OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection.the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
          S hGeom side σ hσ (y.val,tm) ht
          (actual_boundary_cylinder_is_off_surface S.completion side (y,tm))
          (bframe Kb z₀ y i,0)
      exact hn.2.symm.trans
        (same_original_native_section_spatial_derivative_is_its_boundary_connection
          S hGeom side tm ht σ hσ y (bframe Kb z₀ y i))
    have hBoundaryGerm : D σb y (bframe Kb z₀ y i) =
        D (fun b => α b (bframe Kb z₀ b j)) y (bframe Kb z₀ y i) :=
      boundary_connection_respects_the_same_section_germ Kb
        (S.boundary side).val (S.boundary side).property.1 σb _ y hGerm _
    let L : TangentSpace (𝓡 4) (q y) →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
      AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((originalActualAdjointEndCoefficientLinear S.bundle side (q y)).comp
          ((ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) (q y))
            (ASDAdjoint.Fiber S.bundle (q y)) (0 : Fin 1)).symm (a (q y))))
    have hCorrection : R (a (q y) (fun _ =>
        CovariantSobolev.leviCivitaFormula S.metricData.metric (X j) (X i) (q y))) =
        ∑ k : Fin 3, Γ i j k • α y (bframe Kb z₀ y k) := by
      change L (CovariantSobolev.leviCivitaFormula S.metricData.metric
        (X j) (X i) (q y)) = _
      rw [hConn i j,map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_smul]
      congr 1
      change R (a (q y) (fun _ => X k (q y))) = α y (bframe Kb z₀ y k)
      rw [hPoint k]
      exact (hα y (bframe Kb z₀ y k)).symm
    have hj := (actual_rank_one_first_jet_has_its_same_end_covariant_formula
      S hGeom a ha (X i) (X j) (hSmooth i) (hSmooth j)
      side (y.val,tm) ht
      (actual_boundary_cylinder_is_off_surface S.completion side (y,tm))
      (bframe Kb z₀ y i,0) (hPoint i)).1
    change R (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val a 1 (q y) ![X i (q y),X j (q y)]) =
      boundaryCovariantRead S side σ (y.val,tm)
        (actual_boundary_cylinder_is_off_surface S.completion side (y,tm))
        (bframe Kb z₀ y i,0) -
      R (a (q y) (fun _ => CovariantSobolev.leviCivitaFormula S.metricData.metric
        (X j) (X i) (q y))) at hj
    rw [hBoundary,hBoundaryGerm,hCorrection,hPoint i,hPoint j] at hj
    exact hj.symm
  exact ⟨Γ,hSym,hMetric,hRow⟩

/-- The original +div boundary-Hessian row of an actual rank-one slice is
the inverse-Gram contraction of the same native first covariant jet.
The spatial read premise is the literal read supplied by
original_smooth_rank_one_end_slice_has_its_same_smooth_extended_field;
all local smooth fields and Levi-Civita coefficients come from Raw geometry. -/
theorem original_spatial_divergence_is_the_same_first_jet_contraction
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : (ν : ℝ) ≠ 0) :
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime),
      1 < tm.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      let D := GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3)
        (S.boundary side).val (S.boundary side).property.1
      let hD := GaugeGeometry.hilbertNativeAdjointConnection_contMDiff (𝓡 3)
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      ∀ (α : SphereIntegration.ConeSmoothOneForm Kb SU2HilbertTrace.HilbertSU2),
        (∀ b v, α b v = AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficient S.bundle side (q b)
            (a (q b) (fun _ => ASDGeometry.endVector S.completion side (b.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (b,tm)) (v,0))))) →
        ∀ y : B,
          let V := fun j : Fin 3 => ASDGeometry.endVector S.completion side (y.val,tm)
            (actual_boundary_cylinder_is_off_surface S.completion side (y,tm))
            (bframe Kb z₀ y j,0)
          let R := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
          SphereIntegration.coneSmoothCoordinateDivergence Kb hν z₀ D hD α y =
            ∑ i : Fin 3, ∑ j : Fin 3, raisedEntries Kb (ν : ℝ) z₀ y i j •
              R (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
                S.nativeAdjoint.val a 1 (q y) ![V i,V j]) := by
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a ha side z₀ tm ht Kb B q D hD α hα y V R
  obtain ⟨Γ,hSym,hMetric,hRow⟩ :=
    original_spatial_first_jet_has_its_same_corrected_boundary_rows
      S hGeom a ha side z₀ tm ht α hα y
  rw [cone_divergence_from_actual_spatial_connection Kb hν z₀ D hD α y Γ hSym hMetric]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun z : SU2HilbertTrace.HilbertSU2 =>
    raisedEntries Kb (ν : ℝ) z₀ y i j • z) (hRow i j)

end Pro002Resume.OriginalEndSpatialDivergenceRow
