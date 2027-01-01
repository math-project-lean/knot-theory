import KnotHolonomy.ContractRevision20261029.ActualEndSuspensionTensor
import KnotHolonomy.ContractRevision20261029.ActualEndTargetTensor
import KnotHolonomy.ContractRevision20261029.ActualEndSmoothTestReadout

/-! Exact scalar/time normalization of the SAME physical L2 reconstruction.
Only coordinate zero is signed. Norm, inverse and physical domain/target
readback are proved; no Sobolev admission follows merely from this L2 step. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualEndSignedL2Readback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeProductEndInverse
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeEndTranslation NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndSuspensionL2 ActualEndSuspensionTensor ActualEndTargetTensor ActualEndSmoothTestReadout

def actualScalarSignCoordinates (c : ℝ) (v : RealForm) : RealForm :=
  WithLp.toLp 2 (Fin.cases (c • v 0) (fun i => v i.succ))

theorem actualScalarSignCoordinates_continuous (c : ℝ) :
    Continuous (actualScalarSignCoordinates c) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.continuous.comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (continuous_const : Continuous (fun _ : RealForm => c)).smul
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => HilbertSU2) 0)
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => HilbertSU2) j.succ

theorem actualScalarSignCoordinates_involutive (c : ℝ) (hc : c * c = 1) (v : RealForm) :
    actualScalarSignCoordinates c (actualScalarSignCoordinates c v) = v := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change c • (c • v 0) = v 0
    rw [smul_smul,hc,one_smul]
  · rfl

theorem actualScalarSignCoordinates_inner (c : ℝ) (hc : c * c = 1) (v w : RealForm) :
    inner ℝ (actualScalarSignCoordinates c v) (actualScalarSignCoordinates c w) = inner ℝ v w := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  change inner ℝ (c • v 0) (c • w 0) + (∑ i : Fin 3, inner ℝ (v i.succ) (w i.succ)) = _
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,hc,one_mul]

theorem actualScalarSignCoordinates_norm (c : ℝ) (hc : c * c = 1) (v : RealForm) :
    ‖actualScalarSignCoordinates c v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using actualScalarSignCoordinates_inner c hc v v

theorem actualScalarSignCoordinates_memLp {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (c : ℝ) (hc : c * c = 1) {f : X → RealForm} (hf : MemLp f 2 mu) :
    MemLp (fun x => actualScalarSignCoordinates c (f x)) 2 mu := by
  apply hf.of_le ((actualScalarSignCoordinates_continuous c).comp_aestronglyMeasurable
    hf.aestronglyMeasurable)
  exact ae_of_all _ (fun x => (actualScalarSignCoordinates_norm c hc (f x)).le)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- Exact P_c readback of the same actual reconstructed one-tensor. -/
theorem actualEndSignedReconstructedTensor_readback (c : ℝ) (hc : c * c = 1)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndSignedTestReadout S.bundle nu z₀ c side
      (actualEndReconstructedTensor S z₀ side anchor (fun r => actualScalarSignCoordinates c (w r))) p = w p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let T := actualEndReconstructedTensor S z₀ side anchor (fun r => actualScalarSignCoordinates c (w r))
  have hT := actualEndReconstructedTensor_atPoint S hS z₀ side anchor
    (fun r => actualScalarSignCoordinates c (w r)) p ht
  have hL : oneFormLinear T q = actualOneFormReconstruct S.completion nu z₀ side (p.1.val,p.2) hp
      S.bundle S.metricData hS.metric ht (actualScalarSignCoordinates c (w p)) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [oneFormLinear_apply]
    simpa only [ContinuousMultilinearMap.ofSubsingleton_apply_apply] using
      congrArg (fun P => P (fun _ : Fin 1 => v)) hT
  change actualScalarSignCoordinates c
    (actualOneFormCoordinates S.completion nu z₀ side (p.1.val,p.2) hp S.bundle (oneFormLinear T q)) = w p
  rw [hL,actualOneFormCoordinates_reconstruct]
  exact actualScalarSignCoordinates_involutive c hc (w p)

include hS in
/-- Q_c reads back the entire same scalar+selfdual source, retaining both
its scalar component and the original factor two in electric coordinates. -/
theorem actualEndSignedTargetTensors_readback (c : ℝ) (hc : c * c = 1)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    let q := nativeProductEndPoint S.completion side p
    actualScalarSignCoordinates c (actualProductEndTargetCoordinates S.completion nu z₀ side
      (p.1.val,p.2) hp S.bundle
      ((actualEndTargetScalarTensor S side anchor (fun r => actualScalarSignCoordinates c (w r)) q) Fin.elim0)
      (actualEndTargetTwoForm S z₀ side anchor (fun r => actualScalarSignCoordinates c (w r)) q)) = w p := by
  dsimp only
  rw [actualEndTargetTensors_readback S hS z₀ side anchor _ p ht]
  exact actualScalarSignCoordinates_involutive c hc (w p)

include hS in
/-- Original physical L2 for the correctly signed same one-tensor. -/
theorem actualEndSignedReconstructedTensor_memLp (hnu : 0 < nu)
    (c : ℝ) (hc : c * c = 1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (hw : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndReconstructedTensor S z₀ side anchor (fun r => actualScalarSignCoordinates c (w r)))) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side '' nativeProductEndTail K side)) := by
  exact actualEndReconstructedTensor_memLp S hS hnu z₀ side anchor _
    (actualScalarSignCoordinates_memLp _ c hc hw)

#print axioms actualScalarSignCoordinates_inner
#print axioms actualEndSignedReconstructedTensor_readback
#print axioms actualEndSignedTargetTensors_readback
#print axioms actualEndSignedReconstructedTensor_memLp
end KnotHolonomy.ContractRevision20261029.ActualEndSignedL2Readback
end
