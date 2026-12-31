import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead

noncomputable section
open Set Function Bundle
open scoped Manifold BigOperators ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFirstJetColorNorm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
universe u

/-- Every literal temporal/spatial color of a native rank-two tensor is
bounded by its original CFC norm. Its three spatial diagonal colors have
norm at most three times that same norm. The color read is the original
isometric end read, with no added measurability or coordinate bound. -/
theorem same_original_first_jet_colors_and_spatial_trace_use_the_native_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (z₀ : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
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
    let q := ASDGeometry.endPoint S.completion side p hp
    let frame := actualEndMetricFrame S side p hp z₀
    let R := fun v : ASDAdjoint.Fiber S.bundle q =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle side q v)
    ∀ a : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q),
      let read := CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) (p := 2) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a
      (∀ i j : Fin 4, ‖R (a ![frame i,frame j])‖ ≤ ‖read‖) ∧
      ‖∑ l : Fin 3, R (a ![frame l.succ,frame l.succ])‖ ≤ 3 * ‖read‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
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
  intro _P q frame R a read
  obtain ⟨C,hC,_,_⟩ :=
    OriginalASDRegularSourcePRO002NativeEndFiberRead.same_original_end_fiber_coefficient_has_its_actual_isometric_inverse
      S side p hp
  have hNorm (v : ASDAdjoint.Fiber S.bundle q) : ‖R v‖ = ‖v‖ := by
    calc
      _ = ‖C v‖ := congrArg norm (hC v).symm
      _ = _ := C.norm_map v
  have hComponent (i j : Fin 4) : ‖R (a ![frame i,frame j])‖ ≤ ‖read‖ := by
    rw [hNorm]
    have h := (same_original_all_rank_end_frame_has_exact_native_energy_and_component_bounds
      S hGeom hν side p ht hp z₀ 2 a).2 (![i,j] : Fin 2 → Fin 4)
    change ‖a (fun t : Fin 2 => frame (![i,j] t))‖ ≤ ‖read‖ at h
    have hArgs : (fun t : Fin 2 => frame (![i,j] t)) = ![frame i,frame j] := by
      funext t
      fin_cases t <;> rfl
    simpa only [hArgs] using h
  refine ⟨hComponent,?_⟩
  calc
    _ ≤ ∑ l : Fin 3, ‖R (a ![frame l.succ,frame l.succ])‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin 3, ‖read‖ := Finset.sum_le_sum fun l _ => hComponent l.succ l.succ
    _ = 3 * ‖read‖ := by simp

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFirstJetColorNorm
