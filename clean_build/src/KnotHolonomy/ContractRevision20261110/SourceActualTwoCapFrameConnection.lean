import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrameSmooth
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndReference

/-!
The connection equations for the ACTUAL two frame changes. They are
derived from the same physical original connection and original
referenceCoverCoefficients, using genuine global smooth tests with every
prescribed point value. No transition-PDE premise is added to Raw/Input.
These equations identify the original flat-end parallel gauge with the
original regular coefficient equation; the later caller supplies the
already constructed boundary gauge and the actual collar lift.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapFrameConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeEndHilbertAlongMap NativeEndParameterGeometry NativeAdjointModelIdentification
open NativeCurvatureUniqueness NativeCovariantCalculus PositiveWeightSupply
open NativeCoverCoefficientCurvature NativeOrbifoldLiftRegularity NativeOrbifoldBaseDifferential
open SourceActualTwoCapEndFrame SourceActualTwoCapEndReference SourceActualTwoCapEndFrameSmooth

attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

def actualEndModelCoefficient (B : su2) : ModelEnd :=
  nativeHilbertIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((SU2HilbertTrace.adjoint B).comp nativeHilbertIsometry.toContinuousLinearEquiv.toContinuousLinearMap)

theorem actualEndModelCoefficient_apply (B : su2) (A : AdjointModel) :
    actualEndModelCoefficient B A =
      nativeHilbertIsometry.symm (SU2HilbertTrace.adjoint B (nativeHilbertIsometry A)) := rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

def actualEndModelValue (side : Bool) (q : ASDGeometry.Complement G) (A : Fiber E q) : AdjointModel :=
  nativeHilbertIsometry.symm (nativeEndHilbertCoefficient E side q A)

def actualEndModelSection (side : Bool) (T : Section E) : ASDGeometry.Complement G → AdjointModel :=
  fun q => actualEndModelValue E side q (T q)

theorem actualEndModelValue_frame (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A : Fiber E q) :
    actualEndModelValue E side q A = actualEndAdjointFrame E side q hq A := by
  unfold actualEndModelValue
  rw [actualEndHilbertFrame_readout E side q hq]
  exact nativeHilbertIsometry.symm_apply_apply _

variable (J : ASDAdjoint.Geometry E)

theorem actualEndModelSection_contMDiffAt (side : Bool) (T : Section E)
    (hT : SmoothSection E J T) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞ (actualEndModelSection E side T) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact nativeHilbertIsometry.symm.toContinuousLinearEquiv.contDiff.comp_contMDiffAt
    (actualEndHilbertSection_contMDiffAt E J side T hT q hq)

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
theorem actualEndModelReference_physical (side : Bool) (anchor : physicalEndOpen G side)
    (T : Section E) (hT : SmoothSection E J T)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d q.val) (X : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    actualEndModelValue E side q (Dref.val T q X) =
      mvfderiv (𝓡 4) (actualEndModelSection E side T) q X +
        actualEndModelCoefficient
          ⟨(B side).val (endBoundary G side anchor q)
            (mfderiv (𝓡 4) (𝓡 3) (endBoundary G side anchor) q X),(B side).property.1 _ _⟩
          (actualEndModelValue E side q (T q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let L := nativeHilbertIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := congrArg (fun Q => Q X) (clm_mvfderiv_comp (𝓡 4) L
    ((actualEndHilbertSection_contMDiffAt E J side T hT q hq).mdifferentiableAt (by simp)))
  change mvfderiv (𝓡 4) (actualEndModelSection E side T) q X =
    L (mvfderiv (𝓡 4) (actualEndHilbertSection E side T) q X) at hd
  have he := congrArg L (actualEndHilbertReference_physical E J Aref Dref B hA
    side anchor T hT q hq ht X)
  rw [map_add] at he
  rw [hd]
  simp only [actualEndModelCoefficient_apply,actualEndModelValue,
    LinearIsometryEquiv.apply_symm_apply]
  exact he

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions) (s : Completion.Surface d)
  (side : Bool) (anchor : physicalEndOpen S.completion side)

theorem actualOriginalLocalLift_value (T : Section S.bundle)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s)) :
    localLift S.bundle (S.atlas.charts s) T z.val =
      (S.atlas.charts s).fiberIsometry z (T (coverPoint nu (S.atlas.charts s).chart z)) := by
  unfold localLift
  split_ifs with hz
  · rfl
  · exact False.elim (hz z.property)

def originalEndModelPullback (T : Section S.bundle) : Model 4 → AdjointModel :=
  actualEndModelSection S.bundle side T ∘ coverBaseExtension S.bundle (S.atlas.charts s) anchor.val

def originalEndTangentCoefficient (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (v : Model 4) : ModelEnd := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let q := coverPoint nu (S.atlas.charts s).chart z
  let X := coverTangent nu (S.atlas.charts s).chart z v
  exact actualEndModelCoefficient
    ⟨(S.boundary side).val (endBoundary S.completion side anchor q)
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) q X),
      (S.boundary side).property.1 _ _⟩

theorem originalEndModelPullback_frame_germ (T : Section S.bundle)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (hz : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side) :
    originalEndModelPullback S s side anchor T =ᶠ[𝓝 z.val]
      fun y => actualOriginalToEndModelField S.bundle (S.atlas.charts s) side y
        (localLift S.bundle (S.atlas.charts s) T y) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let C := S.atlas.charts s
  let f := coverBaseExtension S.bundle C anchor.val
  have hf : ContinuousAt f z.val := (coverBaseExtension_contMDiffAt S.bundle C anchor.val z).continuousAt
  have hend : ∀ᶠ y in 𝓝 z.val, (f y).val ∈ actualEndOpen S.completion side := by
    have hfp : (f z.val).val ∈ actualEndOpen S.completion side := by
      dsimp only [f]
      rw [coverBaseExtension_apply]
      exact hz
    have he : ∀ᶠ q : ASDGeometry.Complement S.completion in 𝓝 (f z.val),
        q.val ∈ actualEndOpen S.completion side :=
      (physicalEndOpen S.completion side).isOpen.mem_nhds hfp
    exact hf.eventually he
  filter_upwards [C.offAxis_open.mem_nhds z.property,hend] with y hy hye
  have hye' : (coverPoint nu C.chart ⟨y,hy⟩).val ∈ actualEndOpen S.completion side := by
    simpa only [f,coverBaseExtension_apply S.bundle C anchor.val ⟨y,hy⟩] using hye
  change actualEndModelValue S.bundle side (f y) (T (f y)) = _
  dsimp only [f]
  rw [coverBaseExtension_apply S.bundle C anchor.val ⟨y,hy⟩,
    actualEndModelValue_frame S.bundle side _ hye']
  rw [actualOriginalLocalLift_value S s T ⟨y,hy⟩]
  exact (actualOriginalToEndModelField_physical S.bundle C side ⟨y,hy⟩ hye' _).symm

theorem originalEndModelPullback_fderiv (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (hz : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    fderiv ℝ (originalEndModelPullback S s side anchor T) z.val v =
      mvfderiv (𝓡 4) (actualEndModelSection S.bundle side T)
        (coverPoint nu (S.atlas.charts s).chart z) (coverTangent nu (S.atlas.charts s).chart z v) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let C := S.atlas.charts s
  have hsection := (actualEndModelSection_contMDiffAt S.bundle S.adjoint side T hT
    (coverPoint nu C.chart z) hz).mdifferentiableAt (by simp)
  have hbase := (coverBaseExtension_contMDiffAt S.bundle C anchor.val z).mdifferentiableAt (by simp)
  have hv := mvfderiv_comp_apply_of_eq z.val hsection hbase
    (coverBaseExtension_apply S.bundle C anchor.val z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  change mvfderiv 𝓘(ℝ,Model 4) (originalEndModelPullback S s side anchor T) z.val
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) = _ at hv
  rw [mvfderiv_eq_fderiv] at hv
  change fderiv ℝ (originalEndModelPullback S s side anchor T) z.val v =
    mvfderiv (𝓡 4) (actualEndModelSection S.bundle side T) (coverPoint nu C.chart z)
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (coverBaseExtension S.bundle C anchor.val) z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) at hv
  rw [coverBaseExtension_mfderiv_apply S.bundle C anchor.val z v] at hv
  exact hv

include hS in
/-- The ACTUAL original-to-end frame obeys its connection equation.
Every coefficient value is tested by a constructed global smooth section. -/
theorem actualOriginalToEndModelField_referencePDE
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (hz : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v : Model 4) (A : AdjointModel) :
    fderiv ℝ (actualOriginalToEndModelField S.bundle (S.atlas.charts s) side) z.val v A +
      originalEndTangentCoefficient S s side anchor z v
        (actualOriginalToEndModelField S.bundle (S.atlas.charts s) side z.val A) =
      actualOriginalToEndModelField S.bundle (S.atlas.charts s) side z.val
        (referenceCoverCoefficients S hS s z.val v A) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let q := coverPoint nu C.chart z
  let X := coverTangent nu C.chart z v
  let H := actualOriginalToEndModelField S.bundle C side
  let R := originalEndTangentCoefficient S s side anchor z v
  obtain ⟨T,hT,hTq⟩ := smoothSection_value_exists (𝓡 4) AdjointModel (Fiber S.bundle)
    q ((C.fiberIsometry z).symm A)
  let u := localLift S.bundle C T
  have hu : u z.val = A := by
    change localLift S.bundle (S.atlas.charts s) T z.val = A
    rw [actualOriginalLocalLift_value S s T z]
    change C.fiberIsometry z (T q) = A
    rw [hTq,LinearIsometryEquiv.apply_symm_apply]
  have hphys (P : Fiber S.bundle q) : actualEndModelValue S.bundle side q P = H z.val (C.fiberIsometry z P) := by
    rw [actualEndModelValue_frame S.bundle side q hz]
    exact (actualOriginalToEndModelField_physical S.bundle C side z hz P).symm
  have hvalue : actualEndModelValue S.bundle side q (T q) = H z.val (u z.val) := by
    rw [hphys]
    change H z.val (C.fiberIsometry z (T q)) =
      H z.val (localLift S.bundle (S.atlas.charts s) T z.val)
    rw [actualOriginalLocalLift_value S s T z]
  have hc := (referenceCoverCoefficients_condition S hS s).2.2 T hT z v
  rw [fderivWithin_of_isOpen C.offAxis_open z.property] at hc
  have he := actualEndModelReference_physical S.bundle S.adjoint S.reference S.nativeAdjoint
    S.boundary hS.ends side anchor T hT q hz ht X
  change actualEndModelValue S.bundle side q (S.nativeAdjoint.val T q X) =
    mvfderiv (𝓡 4) (actualEndModelSection S.bundle side T) q X +
      R (actualEndModelValue S.bundle side q (T q)) at he
  rw [hphys,hvalue,←originalEndModelPullback_fderiv S s side anchor T hT z hz v] at he
  have hHd : DifferentiableAt ℝ H z.val :=
    (actualOriginalToEndModelField_contDiffAt S.bundle C side z hz).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ u z.val :=
    ((localLift_contDiffOn S.bundle S.adjoint C T hT).contDiffAt
      (C.offAxis_open.mem_nhds z.property)).differentiableAt (by simp)
  have hder := (originalEndModelPullback_frame_germ S s side anchor T z hz).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hHd hud] at hder
  have hdv := congrArg (fun L => L v) hder
  change fderiv ℝ (originalEndModelPullback S s side anchor T) z.val v =
    H z.val (fderiv ℝ u z.val v) + fderiv ℝ H z.val v (u z.val) at hdv
  rw [hdv] at he
  have hcu := congrArg (H z.val) hc
  rw [map_add] at hcu
  have h : fderiv ℝ H z.val v (u z.val) + R (H z.val (u z.val)) =
      H z.val (referenceCoverCoefficients S hS s z.val v (u z.val)) := by
    apply add_left_cancel (a := H z.val (fderiv ℝ u z.val v))
    calc
      _ = (H z.val (fderiv ℝ u z.val v) + fderiv ℝ H z.val v (u z.val)) +
          R (H z.val (u z.val)) := (add_assoc _ _ _).symm
      _ = H z.val (C.fiberIsometry z (S.nativeAdjoint.val T q X)) := he.symm
      _ = _ := hcu.symm
  simpa only [hu] using h

include anchor in
theorem actualModelFrames_inverse_germ
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (hz : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (A : AdjointModel) :
    (fun y => actualOriginalToEndModelField S.bundle (S.atlas.charts s) side y
      (actualEndToOriginalModelField S.bundle (S.atlas.charts s) side y A)) =ᶠ[𝓝 z.val]
      (fun _ => A) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let C := S.atlas.charts s
  let f := coverBaseExtension S.bundle C anchor.val
  have hend : ∀ᶠ y in 𝓝 z.val, (f y).val ∈ actualEndOpen S.completion side := by
    have hf : ContinuousAt f z.val :=
      (coverBaseExtension_contMDiffAt S.bundle C anchor.val z).continuousAt
    have hfp : (f z.val).val ∈ actualEndOpen S.completion side := by
      dsimp only [f]
      rw [coverBaseExtension_apply]
      exact hz
    have he : ∀ᶠ q : ASDGeometry.Complement S.completion in 𝓝 (f z.val),
        q.val ∈ actualEndOpen S.completion side :=
      (physicalEndOpen S.completion side).isOpen.mem_nhds hfp
    exact hf.eventually he
  filter_upwards [C.offAxis_open.mem_nhds z.property,hend] with y hy hye
  have hye' : (coverPoint nu C.chart ⟨y,hy⟩).val ∈ actualEndOpen S.completion side := by
    simpa only [f,coverBaseExtension_apply S.bundle C anchor.val ⟨y,hy⟩] using hye
  exact actualEndToOriginalModelField_right_inverse S.bundle C side ⟨y,hy⟩ hye' A

include hS in
/-- The inverse ACTUAL end-to-original frame has the dual connection law.
This follows by differentiating its actual inverse identity, without any
additional inverse-PDE input. -/
theorem actualEndToOriginalModelField_referencePDE
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (hz : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v : Model 4) (A : AdjointModel) :
    fderiv ℝ (actualEndToOriginalModelField S.bundle (S.atlas.charts s) side) z.val v A +
      referenceCoverCoefficients S hS s z.val v
        (actualEndToOriginalModelField S.bundle (S.atlas.charts s) side z.val A) =
      actualEndToOriginalModelField S.bundle (S.atlas.charts s) side z.val
        (originalEndTangentCoefficient S s side anchor z v A) := by
  let C := S.atlas.charts s
  let Gf := actualEndToOriginalModelField S.bundle C side
  let H := actualOriginalToEndModelField S.bundle C side
  let R := originalEndTangentCoefficient S s side anchor z v
  let Bv := referenceCoverCoefficients S hS s z.val v
  have hGd : DifferentiableAt ℝ Gf z.val :=
    (actualEndToOriginalModelField_contDiffAt S.bundle C side z hz).differentiableAt (by simp)
  have hHd : DifferentiableAt ℝ H z.val :=
    (actualOriginalToEndModelField_contDiffAt S.bundle C side z hz).differentiableAt (by simp)
  have hGA : DifferentiableAt ℝ (fun y => Gf y A) z.val := hGd.clm_apply (differentiableAt_const A)
  have hd := (actualModelFrames_inverse_germ S s side anchor z hz A).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hHd hGA,fderiv_clm_apply hGd (differentiableAt_const A)] at hd
  simp only [fderiv_fun_const] at hd
  have hdv := congrArg (fun L => L v) hd
  have hzero : H z.val (fderiv ℝ Gf z.val v A) + fderiv ℝ H z.val v (Gf z.val A) = 0 := by
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,Pi.zero_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add] using hdv
  have hP := actualOriginalToEndModelField_referencePDE S hS s side anchor z hz ht v (Gf z.val A)
  rw [actualEndToOriginalModelField_right_inverse S.bundle C side z hz] at hP
  have hsum : H z.val (fderiv ℝ Gf z.val v A + Bv (Gf z.val A)) = R A := by
    rw [map_add]
    calc
      _ = H z.val (fderiv ℝ Gf z.val v A) +
          (fderiv ℝ H z.val v (Gf z.val A) + R A) := by rw [hP]
      _ = (H z.val (fderiv ℝ Gf z.val v A) +
          fderiv ℝ H z.val v (Gf z.val A)) + R A := (add_assoc _ _ _).symm
      _ = R A := by rw [hzero,zero_add]
  have hg := congrArg (Gf z.val) hsum
  rw [actualEndToOriginalModelField_left_inverse S.bundle C side z hz] at hg
  exact hg

#print axioms actualOriginalToEndModelField_referencePDE
#print axioms actualEndToOriginalModelField_referencePDE
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapFrameConnection
