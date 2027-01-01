import KnotHolonomy.ContractRevision20261029.ActualEndTensorCoreConvergence
import KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
import KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout

/-! The original smooth-core covariant derivative in the actual time
direction, for every tensor degree. The actual product frame is parallel
and the reference time coefficient is zero by the original end law.
These are proved geometric facts, not temporal-gauge inputs for weak F. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualEndTensorTemporalJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndFields NativeProductEndInverse
open NativeProductEndSmoothOneForm NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeProductEndHilbertConnection NativeEndParameterGeometry NativeEndTranslation
open PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualEndTensorReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualParallelEndFrame_exists_global_extension
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ actualEndOpen S.completion side)
    (i : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ X : VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) ∧
      X =ᶠ[𝓝 q] actualParallelEndFrame S.completion nu z0 side anchor i := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hnu : (nu : ℝ) ≠ 0 := by exact_mod_cast hS.metric.1.ne'
  refine Fin.cases ?_ (fun j => ?_) i
  · exact nativeProductEndPushforward_globalExtension S.completion side anchor
      (fun _ => (0,1)) (actualProductEndTimeLift_contMDiff (K := K) side) q hq
  · exact nativeProductEndPushforward_globalExtension S.completion side anchor
      (fun p => (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 j,0))
      (nativeProductEndLeftLift_contMDiff side _
        (patchedConeFrame_contMDiff _ hnu z0 j)) q hq

def actualEndTensorContraction {r : ℕ} (T : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (index : Fin r → Fin 4) : Section S.bundle :=
  fun q => T q (fun j => actualParallelEndFrame S.completion nu z0 side anchor (index j) q)

theorem actualEndTensorContraction_readout {r : ℕ} (T : CovariantTensor S.bundle r)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (index : Fin r → Fin 4) (p : NativeEndProduct K side) :
    nativeProductEndHilbertSection S.bundle side
      (actualEndTensorContraction S T z0 side anchor index) (p.1.val,p.2) =
        actualEndTensorComponent S T z0 side index p := by
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  rw [nativeProductEndHilbertSection_apply S.bundle side _ (p.1.val,p.2) hp]
  change nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
    (T (nativeProductEndPoint S.completion side p)
      (fun j => actualParallelEndFrame S.completion nu z0 side anchor (index j)
        (nativeProductEndPoint S.completion side p))) = _
  simp only [actualParallelEndFrame_atPoint,actualEndTensorComponent]

include hS in
theorem actualEndTensorContraction_smooth_germ {r : ℕ} (T : CovariantTensor S.bundle r)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (index : Fin r → Fin 4) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) :
    ∃ U : Section S.bundle, SmoothSection S.bundle S.adjoint U ∧
      ∀ᶠ x in 𝓝 q, U x = actualEndTensorContraction S T z0 side anchor index x := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  choose X hX heX using (fun j : Fin r =>
    actualParallelEndFrame_exists_global_extension S hS z0 side anchor q hq (index j))
  let U : Section S.bundle := fun x => T x (fun j => X j x)
  have hU : SmoothSection S.bundle S.adjoint U :=
    smoothTensor_along_contMDiff AdjointModel T hT id contMDiff_id
      (fun j x => X j x) hX
  refine ⟨U,hU,?_⟩
  filter_upwards [Filter.eventually_all.mpr heX] with x hx
  exact congrArg (T x) (funext hx)

include hS in
theorem actualEndTensorContraction_readout_contMDiffAt {r : ℕ}
    (T : CovariantTensor S.bundle r)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (index : Fin r → Fin 4) (p : NativeEndProduct K side) :
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (nativeProductEndHilbertSection S.bundle side
        (actualEndTensorContraction S T z0 side anchor index)) (p.1.val,p.2) := by
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  obtain ⟨U,hU,hUC⟩ := actualEndTensorContraction_smooth_germ S hS T hT z0 side anchor index
    (nativeProductEndPoint S.completion side p) ⟨(p.1.val,p.2),rfl⟩
  have hg := actualHilbertSection_germ S.bundle side (p.1.val,p.2) hp U
    (actualEndTensorContraction S T z0 side anchor index) hUC
  exact (nativeProductEndHilbertSection_contMDiffAt S.bundle S.adjoint side U hU
    (p.1.val,p.2) hp).congr_of_eventuallyEq hg.symm

include hS in
/-- Every old slot of the actual tensor frame is parallel in true time,
so its literal original covariant tensor differentiates that contraction. -/
theorem actualEndTensorCovariant_time_contraction {r : ℕ} (T : CovariantTensor S.bundle r)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (index : Fin r → Fin 4) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let q := nativeProductEndPoint S.completion side p
    let e := actualParallelEndFrame S.completion nu z0 side anchor
    nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
      (Fin.cases (e 0 q) (fun j => e (index j) q)) =
      S.nativeAdjoint.val (actualEndTensorContraction S T z0 side anchor index) q (e 0 q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q := nativeProductEndPoint S.completion side p
  let e := actualParallelEndFrame S.completion nu z0 side anchor
  let Z : Fin (r+1) → VectorField (n := 4) (M := ASDGeometry.Complement S.completion) :=
    Fin.cases (e 0) (fun j => e (index j))
  have hq : q.val ∈ actualEndOpen S.completion side := ⟨(p.1.val,p.2),rfl⟩
  have he (i : Fin 4) := (actualParallelEndFrame_contMDiffAt S.completion nu z0 side anchor
    S.metricData hS.metric i q hq).mdifferentiableAt (by simp)
  have hZ (j : Fin (r+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x,Z j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) q :=
    Fin.cases (he 0) (fun j => he (index j)) j
  have h := nativeCovariantTensor_on_differentiable_fields AdjointModel S.metricData.metric
    S.nativeAdjoint.val T hT Z q hZ
  rw [nativeCovariantStep_eq_action] at h
  have hv : (fun j => Z j q) = Fin.cases (e 0 q) (fun j => e (index j) q) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [hv] at h
  have hzero (j : Fin r) : T q (Function.update (fun l => e (index l) q) j
      (leviCivitaFormula S.metricData.metric (e (index j)) (e 0) q)) = 0 := by
    rw [actualParallelEndFrame_along_time S.completion nu z0 side anchor S.metricData hS.metric p ht]
    exact (T q).map_coord_zero j (Function.update_self _ _ _)
  change nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
      (Fin.cases (e 0 q) (fun j => e (index j) q)) =
    S.nativeAdjoint.val (fun x => T x (fun j => e (index j) x)) q (e 0 q)
  simpa only [Z,Fin.cases_zero,Fin.cases_succ,nativeTensorStepAction,hzero,
    Finset.sum_const_zero,sub_zero] using h

include hS in
/-- The actual tensor time component is the time derivative in the SAME
original Hilbert frame, with reference time cancellation derived from
the original EndReferenceCondition. -/
theorem actualEndTensorCovariant_time_readout {r : ℕ} (T : CovariantTensor S.bundle r)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (index : Fin r → Fin 4) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    actualEndTensorComponent S
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      z0 side (Fin.cases 0 index) p =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection S.bundle side
          (actualEndTensorContraction S T z0 side anchor index)) (p.1.val,p.2) (0,1) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualParallelEndFrame S.completion nu z0 side anchor
  let C := actualEndTensorContraction S T z0 side anchor index
  have hq : q.val ∈ actualEndOpen S.completion side := ⟨(p.1.val,p.2),rfl⟩
  obtain ⟨U,hU,hUC⟩ := actualEndTensorContraction_smooth_germ S hS T hT z0 side anchor index q hq
  have hC := smoothTensor_contraction_mdifferentiableAt AdjointModel T hT q
    (fun j => e (index j)) (fun j =>
      (actualParallelEndFrame_contMDiffAt S.completion nu z0 side anchor
        S.metricData hS.metric (index j) q hq).mdifferentiableAt (by simp))
  have hcov := S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hU q).mdifferentiableAt (by simp)) hC (by simp) hUC
  have htime := nativeProductEndHilbertConnection_time S.bundle S.adjoint S.reference S.nativeAdjoint
    S.boundary hS.ends side U hU (p.1.val,p.2) hp ht
  have hg := actualHilbertSection_germ S.bundle side (p.1.val,p.2) hp U C hUC
  have hv : (fun j : Fin (r+1) =>
      actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp (Fin.cases 0 index j)) =
      Fin.cases (e 0 q) (fun j => e (index j) q) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (actualParallelEndFrame_atPoint S.completion nu z0 side anchor p 0).symm
    · exact (actualParallelEndFrame_atPoint S.completion nu z0 side anchor p (index j)).symm
  change nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
    (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
      (fun j => actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
        (Fin.cases 0 index j))) = _
  rw [hv,actualEndTensorCovariant_time_contraction S hS T hT z0 side anchor index p ht]
  change nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
    (S.nativeAdjoint.val C q (e 0 q)) = _
  have hcov' : S.nativeAdjoint.val U q = S.nativeAdjoint.val C q := hcov
  rw [← hcov']
  have h0 : e 0 q = ASDGeometry.endVector S.completion side (p.1.val,p.2) hp (0,1) :=
    actualParallelEndFrame_atPoint S.completion nu z0 side anchor p 0
  rw [h0]
  have hgD : mvfderiv Completion.ambientEndModel
      (nativeProductEndHilbertSection S.bundle side U) (p.1.val,p.2) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection S.bundle side C) (p.1.val,p.2) := hg.mfderiv_eq
  exact htime.trans (congrArg (fun L => L (0,1)) hgD)

#print axioms actualEndTensorCovariant_time_contraction
#print axioms actualEndTensorCovariant_time_readout
end KnotHolonomy.ContractRevision20261029.ActualEndTensorTemporalJet
end
