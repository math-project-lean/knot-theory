import Pro002V004.OriginalEndMeasuredInverseAssembly
import Pro002V004.OriginalEndCompactCoreLiftAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndRegionSmoothFrame
open Pro002V004.OriginalEndMeasuredNativeInverse
open Pro002V004.OriginalEndCompactCoreLift
open Pro002V004.OriginalSignedEndCoefficientAlgebra
open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private pointTensorOfReadout readout_pointTensor pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndCompactCoreLinearLift
universe u

/-- The actual compact strip lift is linear in the unchanged boundary core.
Its values are the existing original InputCore jets in the supplied same
SourceSet. The proof identifies native tensors using the actual end frame,
then uses the pinned original jetMap additivity and homogeneity. -/
theorem actual_source_frames_lift_the_same_compact_boundary_core_linearly
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : 0 < (ν : ℝ))
    (side : Bool) (z₀ : Circle) :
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
    letI : MeasurableSpace P := borel P
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    let Core := FixedCone.compactSmoothCore (ASDGeometry.endKnot (K := K) side) (ν : ℝ) z₀
    let color := fun q : P =>
      AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear S.bundle side q)
    ∀ (U : TopologicalSpace.Opens P) (r : U → B × ↥Completion.PositiveTime),
      Continuous r →
      (∀ q, actualEndMap S.completion side (r q) = q.val) →
      (∀ q, 1 < (r q).2.val) →
      let W := actualEndRegionDirection S.completion side (ν : ℝ) z₀ U r
      ∀ (k : ℕ) (sigma : ℝ) (η : ℝ → ℝ), ContDiff ℝ ∞ η →
      ∀ (J : Set ↥Completion.PositiveTime), IsCompact J →
        (∀ t : ↥Completion.PositiveTime, t ∉ J → η t.val = 0) →
        (∀ (b : B) (t : ↥Completion.PositiveTime), t ∈ J →
          actualEndMap S.completion side (b,t) ∈ U) →
      let XT := ASDLinearization.SourceSpace S.measure k
      let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k
      ∀ (SX : Submodule ℝ XT)
        (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint k),
      ∃ (lift : Core →ₗ[ℝ] SX) (core : Core → NativeCore),
        (∀ u, lift u = actualOriginalCoreInSourceSubmodule S k SX hSX (core u)) ∧
        (∀ (u : Core) (q : U) (i : Fin 4),
          color q.val ((core u).val.val q.val (fun _ => W i q.val)) =
            η (r q).2.val • temporalSignedRead sigma
              (FixedCone.fieldCoordinates (ASDGeometry.endKnot (K := K) side) (ν : ℝ) z₀
                (FixedCone.smoothNativeField _ u.val) (r q).1) i) ∧
        (∀ (u : Core) (q : P), q ∉ U → (core u).val.val q = 0) ∧
        (∀ (u : Core) (q : P),
          q ∉ actualEndMap S.completion side ''
            (tsupport (FixedCone.fieldCoordinates (ASDGeometry.endKnot (K := K) side)
              (ν : ℝ) z₀ (FixedCone.smoothNativeField _ u.val)) ×ˢ J) →
          (core u).val.val q = 0) := by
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
  letI : MeasurableSpace P := borel P
  intro _P B Core color U r hr hInv hFar W k sigma η hη J hJ hηZero hJU
  intro XT NativeCore SX hSX
  let coordinates (u : Core) := FixedCone.fieldCoordinates
    (ASDGeometry.endKnot (K := K) side) (ν : ℝ) z₀ (FixedCone.smoothNativeField _ u.val)
  have hImage (u : Core) :
      actualEndMap S.completion side '' (tsupport (coordinates u) ×ˢ J) ⊆ U := by
    rintro q ⟨p,hp,rfl⟩
    exact hJU p.1 p.2 hp.2
  have hLift (u : Core) : ∃ b : NativeCore,
      (∀ (q : U) (i : Fin 4), color q.val (b.val.val q.val (fun _ => W i q.val)) =
        η (r q).2.val • temporalSignedRead sigma (coordinates u (r q).1) i) ∧
      (∀ q : P,
        q ∉ actualEndMap S.completion side '' (tsupport (coordinates u) ×ˢ J) →
        b.val.val q = 0) := by
    obtain ⟨b,hRead,hZero⟩ :=
      actual_source_frames_lift_the_same_compact_boundary_hessian_core
        S hFrame hGeom hν side z₀ U r hr hInv hFar k sigma u η hη J hJ hηZero (hImage u)
    exact ⟨b,hRead,hZero⟩
  choose core hCoreRead hCoreSupport using hLift
  have hCoreZero (u : Core) (q : P) (hq : q ∉ U) : (core u).val.val q = 0 :=
    hCoreSupport u q (fun h => hq (hImage u h))
  obtain ⟨R,hR,_hRMeas,_hRNorm⟩ :=
    actual_source_frames_measure_every_same_end_native_inverse
      S hFrame hGeom hν side z₀ U r hr hInv hFar 1
  have hTensorEq (a b : ASDAdjoint.CovariantTensor S.bundle 1)
      (hRead : ∀ (q : U) (i : Fin 4),
        color q.val (a q.val (fun _ => W i q.val)) =
          color q.val (b q.val (fun _ => W i q.val)))
      (ha : ∀ q : P, q ∉ U → a q = 0)
      (hb : ∀ q : P, q ∉ U → b q = 0) : a = b := by
    funext q
    by_cases hq : q ∈ U
    · let qu : U := ⟨q,hq⟩
      have hArray : R qu (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (a q)) =
          R qu (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis (b q)) := by
        rw [hR qu a,hR qu b]
        apply PiLp.ext
        intro α
        have hArgs : (fun j : Fin 1 => W (α j) q) = (fun _ : Fin 1 => W (α 0) q) := by
          funext j
          fin_cases j
          rfl
        change color q (a q (fun j => W (α j) q)) = color q (b q (fun j => W (α j) q))
        rw [hArgs]
        exact hRead qu (α 0)
      have hNative := (R qu).injective hArray
      have ht := congrArg (pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 1) hNative
      simpa only [pointTensor_readout] using ht
    · rw [ha q hq,hb q hq]
  let addCore := core_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 k
  let smulCore := core_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 k
  have hCoordinatesAdd (u v : Core) (b : B) :
      coordinates (u+v) b = coordinates u b + coordinates v b := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have hCoordinatesSmul (c : ℝ) (u : Core) (b : B) :
      coordinates (c • u) b = c • coordinates u b := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have hCoreAdd (u v : Core) : core (u+v) = addCore (core u) (core v) := by
    apply Subtype.ext
    apply Subtype.ext
    apply hTensorEq
    · intro q i
      change color q.val ((core (u+v)).val.val q.val (fun _ => W i q.val)) =
        color q.val (((core u).val.val q.val + (core v).val.val q.val) (fun _ => W i q.val))
      rw [ContinuousMultilinearMap.add_apply,map_add,hCoreRead,hCoreRead,hCoreRead]
      rw [hCoordinatesAdd]
      have hs : temporalSignedRead sigma
          (coordinates u (r q).1 + coordinates v (r q).1) i =
          temporalSignedRead sigma (coordinates u (r q).1) i +
            temporalSignedRead sigma (coordinates v (r q).1) i :=
        congrArg (fun z : PiLp 2 (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2) => z i)
          ((temporalSignedLinear sigma).map_add
            (coordinates u (r q).1) (coordinates v (r q).1))
      change η (r q).2.val • temporalSignedRead sigma (coordinates u (r q).1 + coordinates v (r q).1) i = _
      rw [hs,smul_add]
    · exact hCoreZero (u+v)
    · intro q hq
      change (core u).val.val q + (core v).val.val q = 0
      rw [hCoreZero u q hq,hCoreZero v q hq,add_zero]
  have hCoreSmul (c : ℝ) (u : Core) : core (c • u) = smulCore c (core u) := by
    apply Subtype.ext
    apply Subtype.ext
    apply hTensorEq
    · intro q i
      change color q.val ((core (c • u)).val.val q.val (fun _ => W i q.val)) =
        color q.val ((c • (core u).val.val q.val) (fun _ => W i q.val))
      rw [ContinuousMultilinearMap.smul_apply,map_smul,hCoreRead,hCoreRead,hCoordinatesSmul]
      have hs : temporalSignedRead sigma (c • coordinates u (r q).1) i =
          c • temporalSignedRead sigma (coordinates u (r q).1) i :=
        congrArg (fun z : PiLp 2 (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2) => z i)
          ((temporalSignedLinear sigma).map_smul c (coordinates u (r q).1))
      rw [hs]
      exact smul_comm _ _ _
    · exact hCoreZero (c • u)
    · intro q hq
      change c • (core u).val.val q = 0
      rw [hCoreZero u q hq,smul_zero]
  let up := actualOriginalCoreInSourceSubmodule S k SX hSX
  let lift : Core →ₗ[ℝ] SX :=
    { toFun := fun u => up (core u)
      map_add' := fun u v => by
        rw [hCoreAdd]
        apply Subtype.ext
        exact jetMap_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 k (core u) (core v)
      map_smul' := fun c u => by
        rw [hCoreSmul]
        apply Subtype.ext
        exact jetMap_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 k c (core u) }
  exact ⟨lift,core,fun _ => rfl,hCoreRead,hCoreZero,hCoreSupport⟩

end Pro002V004.OriginalEndCompactCoreLinearLift
