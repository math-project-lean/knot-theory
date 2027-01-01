import KnotHolonomy.ContractRevision20261029.ContinuousTensorEndReadout
import KnotHolonomy.ContractRevision20261029.ActualWeakEndASDRows
import KnotHolonomy.ContractRevision20261029.ActualWeakEndBandTime
import KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime

/-! The SAME weak curvature's genuine electric field in the original
boundary RealForm. Continuity is obtained from the already proved C0
representative and the actual end frame. Vector measurability is proved
directly, before the original physical L2 estimate is transported.
The scalar coordinate is zero; no scalar row of the original Hessian is
discarded or asserted to vanish. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndElectricL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeProductEndElectricForm
open NativeProductEndSmoothOneForm NativeProductEndInverse NativeEndTranslation
open NativeEndHilbertAlongMap NativeEndParameterGeometry NativeOriginalEndNonlinearIntegrability
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
open ContinuousTensorEndReadout ActualWeakEndProductEnergy ActualWeakEndBandTime

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualWeakEndElectricCoordinates
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : RealForm :=
  WithLp.toLp 2 (Fin.cases 0 (fun i : Fin 3 =>
    nativeProductEndElectricField S.bundle (actualRegularCurvature S hS u) side p.2 p.1
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i)))

/-- The actual C0 physical curvature supplies actual vector-valued C0
electric coordinates, without a new smoothness assumption. -/
theorem actualWeakEndElectricCoordinates_continuous
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Continuous (actualWeakEndElectricCoordinates S hS u z0 side) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hcoord (i : Fin 3) : Continuous
      (fun p : NativeEndProduct K side =>
        nativeProductEndElectricField S.bundle (actualRegularCurvature S hS u) side p.2 p.1
          (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let f := nativeProductEndPoint S.completion side
    let anchor : physicalEndOpen S.completion side := ⟨f p,⟨(p.1.val,p.2),rfl⟩⟩
    let e (j : Fin 2) := actualParallelEndFrame S.completion nu z0 side anchor (![0,i.succ] j)
    have hf := nativeProductEndPoint_contMDiff S.completion side p
    have he (j : Fin 2) := actualParallelEndFrame_contMDiffAt S.completion nu z0
      side anchor S.metricData hS.metric (![0,i.succ] j) (f p) ⟨(p.1.val,p.2),rfl⟩
    have hc := continuousTensor_end_readout_continuousAt S.bundle S.adjoint side
      (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
      (actualRegularCurvature_model_continuousOn S hS u) f p hf.continuousAt
      ⟨(p.1.val,p.2),rfl⟩ (fun j r => e j (f r))
      (fun j => (he j).continuousAt.comp hf.continuousAt)
    apply hc.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro r
    have hp := (nativeOpenEnd_offAxis_iff S.completion side (r.1.val,r.2)).mpr r.1.property
    change nativeProductEndElectricForm S.bundle (actualRegularCurvature S hS u)
      side (r.1.val,r.2) hp
        (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (ASDGeometry.endBoundaryPoint S.completion side (r.1.val,r.2) hp) i) =
      nativeEndHilbertCoefficient S.bundle side (f r)
        (actualRegularCurvature S hS u (f r) (fun j => e j (f r)))
    rw [nativeProductEndElectricForm_frame]
    have hv : (fun j => e j (f r)) =
        ![actualProductEndFrame S.completion nu z0 side (r.1.val,r.2) hp 0,
          actualProductEndFrame S.completion nu z0 side (r.1.val,r.2) hp i.succ] := by
      funext j
      fin_cases j <;> exact actualParallelEndFrame_atPoint S.completion nu z0 side anchor r _
    rw [hv]
    exact (nativeEndHilbertCoefficient_product S.bundle side (r.1.val,r.2) hp _).symm
  apply (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2)).symm.continuous.comp
  apply continuous_pi
  intro i
  exact Fin.cases continuous_const (fun j => hcoord j) i

theorem actualWeakEndElectricCoordinates_norm_sq
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) :
    ‖actualWeakEndElectricCoordinates S hS u z0 side p‖^2 =
      ∑ i : Fin 3,
        ‖nativeProductEndElectricField S.bundle (actualRegularCurvature S hS u) side p.2 p.1
          (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
  simp only [actualWeakEndElectricCoordinates,PiLp.toLp_apply,
    Fin.cases_zero,Fin.cases_succ,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_add]

/-- Uniform intrinsic domination in the SAME original product frame. -/
theorem actualWeakEndElectricCoordinates_norm_le
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ‖actualWeakEndElectricCoordinates S hS u z0 side p‖ ≤
      32 * actualWeakCurvatureNorm S hS u (nativeProductEndPoint S.completion side p) := by
  let q := nativeProductEndPoint S.completion side p
  let N := actualWeakCurvatureNorm S hS u q
  have hN : 0 ≤ N := norm_nonneg _
  have hc (i : Fin 3) :
      ‖nativeProductEndElectricField S.bundle (actualRegularCurvature S hS u) side p.2 p.1
        (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i)‖ ≤ 16*N := by
    have hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    change ‖nativeProductEndElectricForm S.bundle (actualRegularCurvature S hS u)
      side (p.1.val,p.2) hp
        (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (ASDGeometry.endBoundaryPoint S.completion side (p.1.val,p.2) hp) i)‖ ≤ 16*N
    rw [nativeProductEndElectricForm_frame_norm]
    have h := actualProductEndTensor_component_bound S hS
      (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
      z0 side (p.1.val,p.2) hp ht ![0,i.succ]
    have hv : (fun j : Fin 2 =>
        actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp (![0,i.succ] j)) =
        ![actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp 0,
          actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp i.succ] := by
      funext j
      fin_cases j <;> rfl
    rw [hv] at h
    simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap] at h
    simpa only [N,q,actualWeakCurvatureNorm,nativeTensorCoefficient_norm_eq_original,
      nativeProductEndPoint,
      show ((4^2 : ℕ) : ℝ) = 16 by norm_num] using h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hN)).mp
  rw [actualWeakEndElectricCoordinates_norm_sq]
  calc
    _ ≤ ∑ _i : Fin 3, (16*N)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hN)).mpr (hc i)
    _ ≤ (32*N)^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
      nlinarith [sq_nonneg N]

/-- Genuine vector L2 in exactly the original boundary Hilbert carrier
and original physical product-end measure. -/
theorem actualWeakEndElectricCoordinates_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualWeakEndElectricCoordinates S hS u z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hf := actualWeakEnd_memLp S hS z0 side _ _
    (actualWeakCurvatureNorm_memLp_two S hS hAbelian u)
  apply (hf.const_mul 32).of_le
    (actualWeakEndElectricCoordinates_continuous S hS u z0 side).aestronglyMeasurable
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ht] with p hp
  have h := actualWeakEndElectricCoordinates_norm_le S hS u z0 side p hp
  exact h.trans (le_abs_self _)

#print axioms actualWeakEndElectricCoordinates_continuous
#print axioms actualWeakEndElectricCoordinates_memLp_two
end KnotHolonomy.ContractRevision20261029.ActualWeakEndElectricL2
end
