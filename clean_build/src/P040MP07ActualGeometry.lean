import P040MP07PositiveRegularity
import P040MP07SourceProductSmooth
import P040SphereSmoothCharts
import P040DG11OriginalClosedSignedPairing

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
open Set Function Filter Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open DG08 DG08.NativeCut CurrentSphereGeometry GC01 GC02 DG01 DG07 P040DG11 P040Sphere
open DG10R986 DG10R987 DG10R991 DG10C993 DG10R992

/-- The source chart uses the original outward sphere orientation on
both factors and the fixed ordered 2+2 coordinates, then centers at the zero. -/
def actualSourceChart (z : Sphere2 × Sphere2) :
    OpenPartialHomeomorph (Sphere2 × Sphere2) E4 :=
  centeredSphereProductChart (spherePositiveChart z.1) (spherePositiveChart z.2) z.1 z.2

theorem actualSourceChart_mem (z : Sphere2 × Sphere2) : z ∈ (actualSourceChart z).source :=
  centeredSphereProductChart_mem _ _ _ _ (spherePositiveChart_source z.1) (spherePositiveChart_source z.2)

theorem actualSourceChart_center (z : Sphere2 × Sphere2) : actualSourceChart z z = 0 :=
  centeredSphereProductChart_center _ _ _ _

theorem actualSourceChart_forward_smooth (z : Sphere2 × Sphere2) :
    ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ,E4) ∞ (actualSourceChart z) (actualSourceChart z).source :=
  centeredSphereProductChart_forward_smooth _ _ _ _
    (spherePositiveChart_contMDiffOn z.1) (spherePositiveChart_contMDiffOn z.2)

theorem actualSourceChart_inverse_smooth (z : Sphere2 × Sphere2) :
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun u => ((actualSourceChart z).symm u).1) (actualSourceChart z).target ∧
    ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun u => ((actualSourceChart z).symm u).2) (actualSourceChart z).target :=
  centeredSphereProductChart_inverse_smooth _ _ _ _
    (spherePositiveChart_inverse_contMDiffOn z.1) (spherePositiveChart_inverse_contMDiffOn z.2)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance actualGeometryT2 : T2Space (doubleTop x d n hn) :=
  actualAuxiliaryDouble_hausdorff x d n hn

def firstCopyLeft (f : C(Sphere2,ActualCapInterior x d n hn)) :
    C(Sphere2 × Sphere2,doubleTop x d n hn) :=
  ⟨fun z => firstCopySphereMap x d n hn f z.1,
    (firstCopySphereMap x d n hn f).continuous.comp continuous_fst⟩

def firstCopyRight (g : C(Sphere2,ActualCapInterior x d n hn)) :
    C(Sphere2 × Sphere2,doubleTop x d n hn) :=
  ⟨fun z => firstCopySphereMap x d n hn g z.2,
    (firstCopySphereMap x d n hn g).continuous.comp continuous_snd⟩

def actualCoincidences (f g : C(Sphere2,ActualCapInterior x d n hn)) : Set (Sphere2 × Sphere2) :=
  pairCoincidences (doubleTop x d n hn) (firstCopyLeft x d n hn f) (firstCopyRight x d n hn g)

theorem actualCoincidences_iff (f g : C(Sphere2,ActualCapInterior x d n hn)) (z : Sphere2 × Sphere2) :
    z ∈ actualCoincidences x d n hn f g ↔ (f z.1).val = (g z.2).val := by
  change inclusion (actualBoundary x d n hn) true (f z.1).val =
    inclusion (actualBoundary x d n hn) true (g z.2).val ↔ _
  exact (inclusion_injective (actualBoundary x d n hn) true).eq_iff

/-- Every chart and derivative field is constructed from the native DG10
regular pair. The positive source and target charts introduce no new data. -/
def actualPairTransverseChart
    (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val) →
    ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val) →
    ActualPairRegular x d n hn f g →
    (z : actualCoincidences x d n hn f g) →
    ActualTransverseChart (doubleTop x d n hn) (originalPositiveChart x d n hn)
      (firstCopyLeft x d n hn f) (firstCopyRight x d n hn g) z := by
  letI := capFilledChartedSpace x d n hn
  intro hf hg hreg z
  let e := actualSourceChart z.val
  let H : E4 → E4 := fun u =>
    originalPositiveChart x d n hn (firstCopySphereMap x d n hn f z.val.1)
      (firstCopySphereMap x d n hn g (e.symm u).2) -
    originalPositiveChart x d n hn (firstCopySphereMap x d n hn f z.val.1)
      (firstCopySphereMap x d n hn f (e.symm u).1)
  have hh := actual_pair_positive_target_regular x d n hn f g z.val
    ((actualCoincidences_iff x d n hn f g z.val).mp z.property)
    e (actualSourceChart_mem z.val) (actualSourceChart_forward_smooth z.val)
    (actualSourceChart_inverse_smooth z.val).1 (actualSourceChart_inverse_smooth z.val).2 hf hg hreg
  have hd : DifferentiableAt ℝ H 0 ∧ Bijective (fderiv ℝ H 0) := by
    change DifferentiableAt ℝ H (e z.val) ∧ Bijective (fderiv ℝ H (e z.val)) at hh
    have hzero : e z.val = 0 := actualSourceChart_center z.val
    simpa only [hzero] using hh
  let L : E4 ≃L[ℝ] E4 :=
    (LinearEquiv.ofBijective (fderiv ℝ H 0).toLinearMap hd.2).toContinuousLinearEquiv
  exact {
    chart := e
    point_source := actualSourceChart_mem z.val
    centered := actualSourceChart_center z.val
    derivative := L
    has_derivative := hd.1.hasFDerivAt }

theorem actualPairTransverseChart_chart
    (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ∀ hf hg hreg (z : actualCoincidences x d n hn f g),
      (actualPairTransverseChart x d n hn f g hf hg hreg z).chart = actualSourceChart z.val := by
  intros
  rfl

theorem actualCoincidences_finite
    (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val) →
    ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val) →
    ActualPairRegular x d n hn f g →
    (actualCoincidences x d n hn f g).Finite := by
  letI := capFilledChartedSpace x d n hn
  intro hf hg hreg
  let C := actualPairTransverseChart x d n hn f g hf hg hreg
  have hc : IsCompact (actualCoincidences x d n hn f g) :=
    (isClosed_eq (firstCopyLeft x d n hn f).continuous (firstCopyRight x d n hn g).continuous).isCompact
  exact compact_regular_zeros_finite _ hc (fun z =>
    (C z).regularCoordinates 1 (by norm_num)
      ((C z).stableWindow (originalPositiveChart_mem x d n hn) 1))

#print axioms actualSourceChart_forward_smooth
#print axioms actualPairTransverseChart
#print axioms actualCoincidences_finite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
