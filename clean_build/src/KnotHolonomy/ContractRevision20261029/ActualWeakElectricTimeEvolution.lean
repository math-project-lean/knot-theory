import KnotHolonomy.ContractRevision20261029.ActualWeakElectricHessianCore
import KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching

set_option maxRecDepth 8192

/-! Genuine weak time evolution of the SAME native electric curvature
field, with the ORIGINAL seam sign and original nonlinear Bianchi source.
The curl field is the proved same-core L2 limit of the original native
Hessian's one-form output. No scalar row or maximal-domain conclusion is
assumed or discarded in this one-form component result. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualWeakElectricTimeEvolution
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndSmoothOneForm NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeProductEndElectricForm NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open ActualEndTensorReadout ActualEndTensorTests ActualTensorElectricSlice
open ActualWeakEndASDRows ActualWeakEndBandTime ActualWeakEndFirstJetL2
open ActualWeakEndComponentEvolution ActualWeakElectricHessianCore ActualSeamOrientationMatching
open L2WeakPairingLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualWeakElectricComponent
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i : Fin 3) : NativeEndProduct K side → SU2HilbertTrace.HilbertSU2 :=
  actualEndTensorComponent S
    (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap) z0 side ![0,i.succ]

theorem actualWeakElectricComponent_eq_native
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i : Fin 3) (p : NativeEndProduct K side) :
    actualWeakElectricComponent S hS u z0 side i p =
      nativeProductEndElectricField S.bundle (actualRegularCurvature S hS u) side p.2 p.1
        (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i) := by
  rw [← actualTensorElectricSlice_same_field S (actualRegularCurvature S hS u) side p.2]
  exact (actualTensorElectricSlice_frame S
    (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap) z0 side p.2 p.1 i).symm

set_option maxHeartbeats 300000 in
/-- Actual ASD on the genuine product-tail measure, with the fixed
outer/inner sign proved from the original seam. -/
theorem actualWeakElectricComponent_asd_fixed_sign_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i : Fin 3) :
    ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      actualWeakElectricComponent S hS u z0 side i p + (if side then (1 : ℝ) else -1) •
        actualEndTensorComponent S
          (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
          z0 side ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] p = 0 := by
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have ha := hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae
    (actualWeakEnd_product_asd_rows S hS hAbelian u))
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ha,ht] with p hpASD hpTime
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let F := actualRegularCurvature S hS u
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  have h := (hpASD z0 side (p.1.val,p.2) hp hpTime rfl i).1
  have hH := congrArg H h
  simp only [map_add,map_smul,map_zero] at hH
  rw [actualProductEndOrientationSign_value d S.completion nu hS.metric.1 z0 side _ _] at hH
  have hr (a b : Fin 4) : actualEndTensorComponent S
      (fun q => (F q).toContinuousMultilinearMap) z0 side ![a,b] p =
      H (F q ![e a,e b]) := by
    change H (F q (fun k => e (![a,b] k))) = _
    congr 2
  change actualEndTensorComponent S (fun q => (F q).toContinuousMultilinearMap) z0 side ![0,i.succ] p +
    (if side then (1 : ℝ) else -1) • actualEndTensorComponent S
      (fun q => (F q).toContinuousMultilinearMap)
      z0 side ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] p = 0
  rw [hr,hr]
  exact hH

theorem actualWeakElectric_evolution_pairings_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i : Fin 3)
    (g : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ →
      SU2HilbertTrace.HilbertSU2)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ g)
    (hc : HasCompactSupport g) :
    Integrable (fun p : NativeEndProduct K side => inner ℝ
      (actualWeakElectricComponent S hS u z0 side i p)
      (actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val)))
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    Integrable (fun p : NativeEndProduct K side => inner ℝ
      (actualWeakElectricCurlComponent S hS hAbelian u z0 side i p) (g (p.1,p.2.val)))
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    Integrable (fun p : NativeEndProduct K side => inner ℝ
      (actualEndBianchiCommutator S hS u z0 side 0 (coneHodgeFirst i).succ (coneHodgeSecond i).succ p)
      (g (p.1,p.2.val))) (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hnu : (0 : ℝ) < nu := by exact_mod_cast hS.metric.1
  have htest := actualTensorTest_tail_memLp (ASDGeometry.endKnot (K := K) side) hnu g hg hc
  have htestD := actualTensorTest_time_tail_memLp (ASDGeometry.endKnot (K := K) side) hnu g hg hc
  exact ⟨memLp_two_inner_integrable _
      (actualWeakEndCurvatureComponent_memLp_two S hS hAbelian u z0 side ![0,i.succ]) htestD,
    memLp_two_inner_integrable _
      (actualWeakElectricCurlComponent_memLp_two S hS hAbelian u z0 side i) htest,
    memLp_two_inner_integrable _
      (actualEndBianchiCommutator_memLp_two S hS hAbelian u z0 side 0
        (coneHodgeFirst i).succ (coneHodgeSecond i).succ) htest⟩

set_option maxHeartbeats 400000 in
/-- The actual electric one-form obeys its genuine weak evolution with
the original signed native curl and the SAME nonlinear commutator.
The scalar Hessian equation and maximal-domain assertions remain separate. -/
theorem actualWeakElectric_oneForm_time_evolution
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i : Fin 3)
    (g : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ →
      SU2HilbertTrace.HilbertSU2)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ g)
    (hc : HasCompactSupport g) (hTail : tsupport g ⊆ {p | 1 < p.2}) :
    -(∫ p : NativeEndProduct K side, inner ℝ (actualWeakElectricComponent S hS u z0 side i p)
        (actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val))
        ∂nativeProductEndTailMeasure K (nu : ℝ) side) +
      (if side then (1 : ℝ) else -1) *
        (∫ p : NativeEndProduct K side, inner ℝ
          (actualWeakElectricCurlComponent S hS hAbelian u z0 side i p) (g (p.1,p.2.val))
          ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
      (if side then (1 : ℝ) else -1) *
        (∫ p : NativeEndProduct K side, inner ℝ
          (actualEndBianchiCommutator S hS u z0 side 0 (coneHodgeFirst i).succ (coneHodgeSecond i).succ p)
          (g (p.1,p.2.val)) ∂nativeProductEndTailMeasure K (nu : ℝ) side) := by
  let mu := nativeProductEndTailMeasure K (nu : ℝ) side
  let sigma : ℝ := if side then 1 else -1
  let E := actualWeakElectricComponent S hS u z0 side i
  let B := actualEndTensorComponent S
    (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
    z0 side ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ]
  let testD := fun p : NativeEndProduct K side =>
    actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val)
  have hInt := actualWeakElectric_evolution_pairings_integrable S hS hAbelian u z0 side i g hg hc
  have hpart := actualWeakEnd_component_time_evolution S hS hAbelian u z0 side
    (coneHodgeFirst i).succ (coneHodgeSecond i).succ g hg hc hTail
  change (∫ p : NativeEndProduct K side, inner ℝ
    (actualWeakElectricCurlComponent S hS hAbelian u z0 side i p -
      actualEndBianchiCommutator S hS u z0 side 0 (coneHodgeFirst i).succ (coneHodgeSecond i).succ p)
    (g (p.1,p.2.val)) ∂mu) = -(∫ p, inner ℝ (B p) (testD p) ∂mu) at hpart
  simp only [inner_sub_left] at hpart
  rw [integral_sub hInt.2.1 hInt.2.2] at hpart
  have hEpair : (∫ p, inner ℝ (E p) (testD p) ∂mu) =
      -sigma * (∫ p, inner ℝ (B p) (testD p) ∂mu) := by
    calc
      _ = ∫ p, inner ℝ (-(sigma • B p)) (testD p) ∂mu := by
        apply integral_congr_ae
        filter_upwards [actualWeakElectricComponent_asd_fixed_sign_ae S hS hAbelian u z0 side i]
          with p hp
        change E p + sigma • B p = 0 at hp
        have he : E p = -(sigma • B p) := by
          calc
            E p = E p - (E p + sigma • B p) := by rw [hp,sub_zero]
            _ = _ := by abel
        rw [he]
      _ = _ := by simp only [inner_neg_left,real_inner_smul_left,← neg_mul,integral_const_mul]
  have hscaled := congrArg (fun r : ℝ => sigma*r) hpart
  simp only [mul_sub,mul_neg] at hscaled
  simp only [neg_mul] at hEpair
  change -(∫ p, inner ℝ (E p) (testD p) ∂mu) + sigma * _ = sigma * _
  linarith

#print axioms actualWeakElectricComponent_eq_native
#print axioms actualWeakElectricComponent_asd_fixed_sign_ae
#print axioms actualWeakElectric_evolution_pairings_integrable
#print axioms actualWeakElectric_oneForm_time_evolution
end KnotHolonomy.ContractRevision20261029.ActualWeakElectricTimeEvolution
end
