import KnotHolonomy.ContractRevision20261029.ActualConfigurationNativeMaximal

set_option maxHeartbeats 8000000

/-! The literal [a,a] term in the SAME actual electric spatial-curvature
identity, in the original four-component native Hilbert carrier.  Its
vector product L2 admission follows from SAME ASD curvature and SAME Da;
its quadratic pointwise bound retains SAME unweighted a in both slots. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualSpatialQuadraticCurvature
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndSmoothOneForm NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeProductEndElectricForm NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualWeakEndBandTime ActualWeakEndFirstJetL2
open ActualTensorSpatialOneFormJet ActualConfigurationNativeReadout ActualConfigurationNativeMaximal
open ActualElectricNativeMaximal ActualWeakElectricTimeEvolution ActualWeakEndSpatialCurvature
open ActualSeamOrientationMatching

private theorem signed_quadratic_solve {V : Type*} [AddCommGroup V] [Module ℝ V]
    (side : Bool) (e c b : V) (h : e+(if side then (1 : ℝ) else -1) • (c+b) = 0) :
    b = -((if side then (1 : ℝ) else -1) • e)-c := by
  let sigma : ℝ := if side then 1 else -1
  have hs : sigma*sigma = 1 := by cases side <;> norm_num [sigma]
  have he : sigma • (c+b) = -e := eq_neg_of_add_eq_zero_right h
  have hx := congrArg (fun v => sigma • v) he
  rw [smul_smul,hs,one_smul,smul_neg] at hx
  calc
    b = (c+b)-c := by abel
    _ = -(sigma • e)-c := congrArg (fun v => v-c) hx

private theorem realForm_norm_le_four (v : RealForm) (C : ℝ)
    (hC : ∀ j : Fin 4, ‖v j‖ ≤ C) : ‖v‖ ≤ 4*C := by
  have he : v = ∑ j : Fin 4, PiLp.single 2 j (v j) := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sum,PiLp.ofLp_single,Finset.univ_sum_single]
  calc
    ‖v‖ = ‖∑ j : Fin 4, PiLp.single 2 j (v j)‖ := congrArg norm he
    _ ≤ ∑ j : Fin 4, ‖PiLp.single (β := fun _ : Fin 4 => HilbertSU2) 2 j (v j)‖ :=
      norm_sum_le Finset.univ _
    _ = ∑ j : Fin 4, ‖v j‖ := by simp only [PiLp.norm_single]
    _ ≤ ∑ j : Fin 4, C := Finset.sum_le_sum (fun j _ => hC j)
    _ = 4*C := by simp

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualSpatialBracketComponent
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (i : Fin 3) (p : NativeEndProduct K side) : HilbertSU2 :=
  adjoint (toActual (actualWeakSpatialComponent S hS u z0 side (coneHodgeFirst i) p))
    (actualWeakSpatialComponent S hS u z0 side (coneHodgeSecond i) p)

def actualNativeSpatialQuadratic
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : RealForm :=
  WithLp.toLp 2 (Fin.cases (0 : HilbertSU2)
    (fun i => actualSpatialBracketComponent S hS u z0 side i p))

def actualNativeSpatialCurl
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : RealForm :=
  WithLp.toLp 2 (Fin.cases (0 : HilbertSU2)
    (fun i => actualWeakSpatialCurlComponent S hS u z0 side i p))

/-- The original spatial weak first tensor is exactly the curl readout
supplied by the SAME original configuration maximal graph. -/
theorem actualWeakEndSpatialFirstJet_frame
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (i : Fin 3) :
    actualWeakEndSpatialFirstJet S hS u side p.2 p.1
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 (coneHodgeFirst i))
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 (coneHodgeSecond i)) =
      actualWeakSpatialCurlComponent S hS u.val z0 side i p := by
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  let q := nativeProductEndPoint S.completion side p
  let L := nativeProductEndSpatialLift (G := S.completion) side (p.1.val,p.2) hp
  let Y := patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1
  let D := canonicalDerivative S hS u.val
  have hr (j k : Fin 3) : actualEndTensorComponent S D z0 side ![j.succ,k.succ] p =
      H (D q ![L (Y j),L (Y k)]) := by
    unfold actualEndTensorComponent
    dsimp only
    congr 2
  change H (D q ![L (Y (coneHodgeFirst i)),L (Y (coneHodgeSecond i))]-
      D q ![L (Y (coneHodgeSecond i)),L (Y (coneHodgeFirst i))]) =
    actualEndTensorComponent S D z0 side ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] p -
      actualEndTensorComponent S D z0 side ![(coneHodgeSecond i).succ,(coneHodgeFirst i).succ] p
  rw [map_sub,hr,hr]

set_option maxHeartbeats 350000 in
/-- SAME original electric field, native weak curl and literal [a,a]
satisfy the exact ASD identity on ONE common original product AE set. -/
theorem actualElectric_spatial_quadratic_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, ∀ i : Fin 3,
      actualWeakElectricComponent S hS u z0 side i p + (if side then (1 : ℝ) else -1) •
        (actualWeakSpatialCurlComponent S hS u.val z0 side i p +
          actualSpatialBracketComponent S hS u.val z0 side i p) = 0 := by
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have ha := hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae
    (actualWeakEnd_electric_spatial_polynomial S hS hAbelian u))
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ha,ht] with p hp htime i
  have h := hp z0 side p.2 p.1 htime rfl i
  dsimp only at h
  rw [actualProductEndOrientationSign_value d S.completion nu hS.metric.1 z0 side _ _,
    actualWeakEndSpatialFirstJet_frame S hS u z0 side p i,
    actualTensorSpatialSlice_frame S (canonicalBackground S hS u.val),
    actualTensorSpatialSlice_frame S (canonicalBackground S hS u.val),
    ← actualWeakElectricComponent_eq_native S hS u z0 side i p] at h
  exact h

theorem actualSpatialBracketComponent_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i : Fin 3) :
    MemLp (actualSpatialBracketComponent S hS u.val z0 side i) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have he : actualSpatialBracketComponent S hS u.val z0 side i =ᵐ[
      nativeProductEndTailMeasure K (nu : ℝ) side]
      -((if side then (1 : ℝ) else -1) • actualWeakElectricComponent S hS u z0 side i) -
        actualWeakSpatialCurlComponent S hS u.val z0 side i := by
    filter_upwards [actualElectric_spatial_quadratic_ae S hS hAbelian u z0 side] with p hp
    exact signed_quadratic_solve side _ _ _ (hp i)
  apply (memLp_congr_ae he).mpr
  exact (((actualWeakEndCurvatureComponent_memLp_two S hS hAbelian u z0 side ![0,i.succ]).const_smul
    (if side then (1 : ℝ) else -1)).neg).sub
      (actualWeakSpatialCurlComponent_memLp_two S hS u.val z0 side i)

theorem actualNativeSpatialQuadratic_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualNativeSpatialQuadratic S hS u.val z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  apply memLp_piLp_iff.mpr
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact MemLp.zero
  · exact actualSpatialBracketComponent_memLp_two S hS hAbelian u z0 side i

theorem actualNativeSpatialCurl_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualNativeSpatialCurl S hS u z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  apply memLp_piLp_iff.mpr
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact MemLp.zero
  · exact actualWeakSpatialCurlComponent_memLp_two S hS u z0 side i

/-- Literal SAME a in both slots; no kernel boundedness or new decay
assumption is needed for this quadratic pointwise estimate. -/
theorem actualNativeSpatialQuadratic_norm_le
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ‖actualNativeSpatialQuadratic S hS u z0 side p‖ ≤
      128 * ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (canonicalBackground S hS u) (nativeProductEndPoint S.completion side p)‖^2 := by
  let A := ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (canonicalBackground S hS u) (nativeProductEndPoint S.completion side p)‖
  have hA (i : Fin 3) : ‖actualWeakSpatialComponent S hS u z0 side i p‖ ≤ 4*A := by
    simpa only [actualWeakSpatialComponent,pow_one,Nat.cast_ofNat] using
      actualEndTensorComponent_norm_le S hS (canonicalBackground S hS u) z0 side ![i.succ] p ht
  have hb (i : Fin 3) : ‖actualSpatialBracketComponent S hS u z0 side i p‖ ≤ 32*A^2 := by
    calc
      _ ≤ 2*‖actualWeakSpatialComponent S hS u z0 side (coneHodgeFirst i) p‖*
          ‖actualWeakSpatialComponent S hS u z0 side (coneHodgeSecond i) p‖ :=
        norm_adjoint_apply_le _ _
      _ ≤ 2*(4*A)*(4*A) := mul_le_mul
        (mul_le_mul_of_nonneg_left (hA (coneHodgeFirst i)) (by norm_num))
        (hA (coneHodgeSecond i)) (norm_nonneg _) (by dsimp [A]; positivity)
      _ = 32*A^2 := by ring
  have h := realForm_norm_le_four (actualNativeSpatialQuadratic S hS u z0 side p) (32*A^2)
    (fun j => Fin.cases (by change ‖(0 : HilbertSU2)‖ ≤ 32*A^2; rw [norm_zero]; positivity)
      (fun i => hb i) j)
  nlinarith

#print axioms actualWeakEndSpatialFirstJet_frame
#print axioms actualElectric_spatial_quadratic_ae
#print axioms actualNativeSpatialQuadratic_memLp_two
#print axioms actualNativeSpatialCurl_memLp_two
#print axioms actualNativeSpatialQuadratic_norm_le
end KnotHolonomy.ContractRevision20261029.ActualSpatialQuadraticCurvature
end
