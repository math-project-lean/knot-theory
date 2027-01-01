import KnotHolonomy.ContractRevision20261029.ActualEndNativeTestCore
import KnotHolonomy.ContractRevision20261029.ActualEndTimePullback

/-! The literal real-time derivative of the SAME genuine physical end
test equals the derivative used in the physical scalar and electric rows.
All qualifications concern the compact smooth test, never a rough unknown. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualEndTestTimeDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeProductEndInverse
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeEndTranslation
open NativeProductEndHilbertConnection NativeProductEndHilbertSpatial NativeEndParameterGeometry
open NativeProductEndFields NativeProductVectorField NativeProductEndCartan
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open ActualEndSmoothTestReadout ActualEndCompactTestExtension ActualEndNativeTestCore
open ActualEndTimePullback

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) (nu : ℕ) (z₀ : Circle)
  (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

include hD in
theorem actualEndTestTimeDerivative_scalar (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side)
    (hsupp : ∀ q, q ∉ C → a q = 0) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
      (actualEndRealTimeTest E nu z₀ c side a) (x,t.val) 0 =
      c • mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualTimeContraction E side anchor a))
        (x.val,t) (0,1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let g := actualEndRealTimeTest E nu z₀ c side a
  have hg := actualEndRealTimeTest_contMDiff E nu z₀ J D hD
    c side anchor a ha C hC hCend hsupp
  have hd := (PiLp.proj 2 (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2) 0).hasFDerivAt.comp_hasDerivAt
    t.val (actualProductTest_time_hasDerivAt (ASDGeometry.endKnot (K := K) side) g hg t.val x)
  have hF := actualEndFieldContraction_contMDiffAt E J side anchor a ha
    (fun _ => (0,1)) (actualProductEndTimeLift_contMDiff (K := K) side) (x,t)
  let L : SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    c • ContinuousLinearMap.id ℝ _
  let F := nativeProductEndHilbertSection E side (actualTimeContraction E side anchor a)
  have hFc : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2)
      (fun p => c • F p) (x.val,t) :=
    (L.contMDiff.contMDiffAt.comp (x.val,t) hF).mdifferentiableAt (by simp)
  have he (s : Completion.PositiveTime) : g (x,s.val) 0 = c • F (x.val,s) := by
    have hs := congrArg (fun v : RealForm => v 0)
      (actualEndRealTimeTest_atPositive E nu z₀ c side a (x,s))
    refine hs.trans ?_
    change c • nativeProductEndHilbertFrame E side (x.val,s) _
      (oneFormLinear a (nativeProductEndPoint G side (x,s))
        (actualProductEndFrame G nu z₀ side (x.val,s) _ 0)) = c • F (x.val,s)
    apply congrArg (fun v : SU2HilbertTrace.HilbertSU2 => c • v)
    rw [show F = nativeProductEndHilbertSection E side (actualTimeContraction E side anchor a) from rfl,
      nativeProductEndHilbertSection_apply]
    exact congrArg (fun v => nativeProductEndHilbertFrame E side (x.val,s) _
      (oneFormLinear a (nativeProductEndPoint G side (x,s)) v))
      (actualOutwardTimeField_atPoint G side anchor (x,s)).symm
  have h := actualEndTime_deriv_of_positive_readout x.val t (fun s => g (x,s) 0)
    (actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (x,t.val) 0)
    hd (fun p => c • F p) hFc he
  have hchain := congrArg (fun P => P (0,1))
    (clm_mvfderiv_comp Completion.ambientEndModel L (hF.mdifferentiableAt (by simp)))
  exact h.trans hchain

include hD in
theorem actualEndTestTimeDerivative_spatial (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side)
    (hsupp : ∀ q, q ∉ C → a q = 0) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (i : Fin 3) :
    actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
      (actualEndRealTimeTest E nu z₀ c side a) (x,t.val) i.succ =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a
          (fun y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ y i)))
        (x.val,t) (0,1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let g := actualEndRealTimeTest E nu z₀ c side a
  let Y := fun y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ y i
  have hg := actualEndRealTimeTest_contMDiff E nu z₀ J D hD
    c side anchor a ha C hC hCend hsupp
  have hd := (PiLp.proj 2 (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2) i.succ).hasFDerivAt.comp_hasDerivAt
    t.val (actualProductTest_time_hasDerivAt (ASDGeometry.endKnot (K := K) side) g hg t.val x)
  have hY := patchedConeFrame_contMDiff (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hD.1.ne') z₀ i
  have hF := actualEndFieldContraction_contMDiffAt E J side anchor a ha
    (fun p => (Y p.1,0)) (nativeProductEndLeftLift_contMDiff side Y hY) (x,t)
  let F := nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a Y)
  have he (s : Completion.PositiveTime) : g (x,s.val) i.succ = F (x.val,s) := by
    have hs := congrArg (fun v : RealForm => v i.succ)
      (actualEndRealTimeTest_atPositive E nu z₀ c side a (x,s))
    refine hs.trans ?_
    rw [show F = nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a Y) from rfl,
      nativeProductEndHilbertSection_apply]
    change nativeProductEndHilbertFrame E side (x.val,s) _
      (oneFormLinear a (nativeProductEndPoint G side (x,s))
        (actualProductEndFrame G nu z₀ side (x.val,s) _ i.succ)) =
      nativeProductEndHilbertFrame E side (x.val,s) _
        (oneFormLinear a (nativeProductEndPoint G side (x,s))
          (nativeProductEndPushforward G side anchor (fun p => (Y p.1,0))
            (nativeProductEndPoint G side (x,s))))
    exact congrArg (fun v => nativeProductEndHilbertFrame E side (x.val,s) _
      (oneFormLinear a (nativeProductEndPoint G side (x,s)) v))
      (nativeProductEndLeftPushforward_atSlice side anchor Y s x).symm
  exact actualEndTime_deriv_of_positive_readout x.val t (fun s => g (x,s) i.succ)
    (actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (x,t.val) i.succ)
    hd F (hF.mdifferentiableAt (by simp)) he

#print axioms actualEndTestTimeDerivative_scalar
#print axioms actualEndTestTimeDerivative_spatial
end KnotHolonomy.ContractRevision20261029.ActualEndTestTimeDerivative
end
