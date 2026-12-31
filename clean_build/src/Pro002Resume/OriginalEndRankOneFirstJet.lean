import Pro002Resume.OriginalEndFirstDerivativeEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff Topology Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndFirstDerivativeEnergy

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Pro002Resume.OriginalEndRankOneFirstJet
universe u

/-- Exact forward normalization of the original rank-one first covariant jet
on both actual ends. Tangent tests are genuine native smooth fields. The
Levi-Civita correction is retained verbatim; no scalar coefficient-frame
measurability or native inverse admission is used. -/
theorem actual_rank_one_first_jet_has_its_same_end_covariant_formula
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
    ∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := P)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) P)) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P)) →
      ∀ (side : Bool) (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime),
        1 < p.2.val →
        ∀ (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
          Set.range (Completion.surfaceMap disk))
          (w : TangentSpace Completion.ambientEndModel p),
          let q := ASDGeometry.endPoint S.completion side p hp
          X q = ASDGeometry.endVector S.completion side p hp w →
          let σ : ASDAdjoint.Section S.bundle := fun q => a q (fun _ => Y q)
          let LC := CovariantSobolev.leviCivitaFormula S.metricData.metric Y X
          let read := fun z : ASDAdjoint.Fiber S.bundle q =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear S.bundle side q z)
          let first := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val a 1 q ![X q,Y q]
          let rhs := boundaryCovariantRead S side σ p hp w -
            read (a q (fun _ => LC q))
          read first = rhs ∧ ‖first‖ = ‖rhs‖ := by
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
  intro _P a ha X Y hX hY side p ht hp w q hXq σ LC read first rhs
  have hσ : ASDAdjoint.SmoothSection S.bundle S.adjoint σ :=
    original_smooth_one_form_evaluated_on_global_vector S.bundle S.adjoint a ha Y hY
  have hEval := original_native_one_form_derivative_evaluation
    S.bundle S.adjoint S.metricData.metric S.nativeAdjoint.val a ha q X Y
    (hX.contMDiffAt.mdifferentiableAt (by simp))
    (hY.contMDiffAt.mdifferentiableAt (by simp))
  have hJet : first = S.nativeAdjoint.val σ q (X q) - a q (fun _ => LC q) := by
    have hj := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1 q)
      ![X q,Y q]
    change CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val a 1 q ![X q,Y q] = _
    rw [← hj]
    have hstep := AdjointHigherCovariantJets.smoothJetTensor_succ
      S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 0
    change AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a ha (0+1) q ![X q,Y q] = _
    rw [hstep]
    exact hEval
  have hNative :=
    OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection.the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
      S hGeom side σ hσ p ht hp w
  have hD : read (S.nativeAdjoint.val σ q (X q)) =
      boundaryCovariantRead S side σ p hp w := by
    rw [hXq]
    exact hNative.2
  have hRead : read first = rhs := by
    rw [hJet]
    change AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side q
        (S.nativeAdjoint.val σ q (X q) - a q (fun _ => LC q))) = _
    rw [map_sub, map_sub]
    exact congrArg (fun z : SU2HilbertTrace.HilbertSU2 =>
      z - read (a q (fun _ => LC q))) hD
  obtain ⟨R,hR,_,_⟩ :=
    OriginalASDRegularSourcePRO002NativeEndFiberRead.same_original_end_fiber_coefficient_has_its_actual_isometric_inverse
      S side p hp
  have hRfirst : R first = rhs := (hR first).trans hRead
  exact ⟨hRead,(R.norm_map first).symm.trans (congrArg norm hRfirst)⟩

end Pro002Resume.OriginalEndRankOneFirstJet
