import KnotHolonomy.ContractRevision20261029.ActualPhysicalEndTranspose

/-! The time part of the genuine physical test transpose is the SAME
covariant first jet. The original end reference law and parallel product
frame supply the identity; no gauge condition or unknown derivative is
introduced. This keeps the minus-time sign explicit in the normal PDE. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualEndTestTransposeFirstJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeProductEndCartan NativeProductEndAdjointFrame NativeEndTranslation
open NativeProductEndHilbertConnection NativeEndParameterGeometry NativeReferenceCurvatureFromSolution
open NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261021
open ActualProductEndTimeField ActualProductEndParallelTime ActualProductEndTemporalJet
open ActualProductEndMixedReadout ActualConeProductCompactTests ActualProductEndCoordinateChart
open ActualEndSmoothTestReadout ActualEndCompactTestExtension ActualEndTestTimeDerivative
open ActualProductEndTimeJetReadout ActualPhysicalEndTranspose ActualPhysicalEndWeakTest

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA hD in
theorem actualProductEndFirstJet_time_spatial_readout (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (i : Fin 3) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndPoint G side (x,t)
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
        ![actualProductEndFrame G nu z₀ side (x.val,t) hp 0,
          actualProductEndFrame G nu z₀ side (x.val,t) hp i.succ]) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a
          (fun y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ y i)))
        (x.val,t) (0,1) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndPoint G side (x,t)
  let Y := fun y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ y i
  have hY := patchedConeFrame_contMDiff (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hD.1.ne') z₀ i
  obtain ⟨Z,hZ,heZ⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun _ => (0,1)) (actualProductEndTimeLift_contMDiff (K := K) side) q ⟨(x.val,t),rfl⟩
  obtain ⟨W,hW,heW⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun p => (Y p.1,0)) (nativeProductEndLeftLift_contMDiff side Y hY) q ⟨(x.val,t),rfl⟩
  have hZq : Z q = actualProductEndFrame G nu z₀ side (x.val,t) hp 0 :=
    heZ.self_of_nhds.trans (actualOutwardTimeField_atPoint G side anchor (x,t))
  have hWq : W q = actualProductEndFrame G nu z₀ side (x.val,t) hp i.succ :=
    heW.self_of_nhds.trans (nativeProductEndLeftPushforward_atSlice side anchor Y t x)
  have heW' : W =ᶠ[𝓝 q] actualParallelEndFrame G nu z₀ side anchor i.succ := heW
  have heZ' : Z =ᶠ[𝓝 q] actualParallelEndFrame G nu z₀ side anchor 0 := heZ
  have hLC : leviCivitaFormula D.metric W Z q = 0 :=
    (nativeLeviCivita_germ_congr D.metric W (actualParallelEndFrame G nu z₀ side anchor i.succ)
      Z (actualParallelEndFrame G nu z₀ side anchor 0) q heW' heZ').trans
      (actualParallelEndFrame_along_time G nu z₀ side anchor D hD (x,t) ht i.succ)
  let TW : Section E := fun r => oneFormLinear a r (W r)
  have hTW : SmoothSection E J TW := originalOneForm_contraction_smooth E J a ha W hW
  have hgW : ∀ᶠ r in 𝓝 q, TW r = actualSpatialContraction E side anchor a Y r := by
    filter_upwards [heW] with r hr
    exact congrArg (oneFormLinear a r) hr
  have hg := actualHilbertSection_germ E side (x.val,t) hp TW
    (actualSpatialContraction E side anchor a Y) hgW
  have hDT := nativeProductEndHilbertConnection_time E J Aref Dref B hA side TW hTW
    (x.val,t) hp ht
  have hd : mvfderiv Completion.ambientEndModel
      (nativeProductEndHilbertSection E side TW) (x.val,t) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a Y))
        (x.val,t) := hg.mfderiv_eq
  rw [hd] at hDT
  have hj := congrArg (nativeProductEndHilbertFrame E side (x.val,t) hp)
    (actualFirstJetTensor_on_fields AdjointModel D.metric Dref.val
      ASDDomains.coefficientBasis a ha Z W q
      ((hZ q).mdifferentiableAt (by simp)) ((hW q).mdifferentiableAt (by simp)))
  have hj' : nativeProductEndHilbertFrame E side (x.val,t) hp
      (actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q ![Z q,W q]) =
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (Dref.val TW q (Z q) - oneFormLinear a q (leviCivitaFormula D.metric W Z q)) := by
    simpa only [TW,oneFormLinear_apply] using hj
  rw [hLC,map_zero,sub_zero,hZq,hWq] at hj'
  exact hj'.trans hDT

/-- This time-readout is a finite contraction of the SAME physical
first jet, with the original scalar sign and all four product slots. -/
def actualEndTimeJetReadout (z₀ : Circle) (c : ℝ) (side : Bool)
    (a : CovariantTensor E 1) (p : NativeEndProduct K side) : RealForm := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint G side p
  let v := fun i => nativeProductEndHilbertFrame E side (p.1.val,p.2) hp
    (actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
      ![actualProductEndFrame G nu z₀ side (p.1.val,p.2) hp 0,
        actualProductEndFrame G nu z₀ side (p.1.val,p.2) hp i])
  exact WithLp.toLp 2 (Fin.cases (c • v 0) (fun i => v i.succ))

include hA hD in
theorem actualEndTestTimeDerivative_eq_firstJet (z₀ : Circle) (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
      (actualEndRealTimeTest E nu z₀ c side a) (p.1,p.2.val) =
      actualEndTimeJetReadout E J nu D Aref Dref z₀ c side a p := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [actualEndTestTimeDerivative_scalar E J nu z₀ D hD c side anchor a ha C hC hCend hsupp p.2 p.1]
    change c • _ = c • _
    apply congrArg (fun v : SU2HilbertTrace.HilbertSU2 => c • v)
    exact (actualProductEndFirstJet_time_time_readout E J nu D hD Aref Dref B hA
      z₀ side anchor a ha p.2 ht p.1).symm
  · rw [actualEndTestTimeDerivative_spatial E J nu z₀ D hD c side anchor a ha C hC hCend hsupp p.2 p.1 j]
    exact (actualProductEndFirstJet_time_spatial_readout E J nu D hD Aref Dref B hA
      z₀ side anchor a ha p.2 ht p.1 j).symm

variable {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actualPhysicalEndTestTranspose_eq_firstJet (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p =
      actualEndPhysicalSmoothRows S.bundle S.adjoint nu z₀ S.metricData S.reference S.nativeAdjoint
        side a ha p - (2 : ℝ) • actualEndTimeJetReadout S.bundle S.adjoint nu S.metricData
          S.reference S.nativeAdjoint z₀ (if side then 1 else -1) side a p := by
  rw [actualPhysicalEndTestTranspose_eq_rows S hS z₀ side anchor a ha C hC hCend hsupp p ht,
    actualEndTestTimeDerivative_eq_firstJet S.bundle S.adjoint nu S.metricData hS.metric
      S.reference S.nativeAdjoint S.boundary hS.ends z₀ (if side then 1 else -1)
      side anchor a ha C hC hCend hsupp p ht]

#print axioms actualProductEndFirstJet_time_spatial_readout
#print axioms actualEndTestTimeDerivative_eq_firstJet
#print axioms actualPhysicalEndTestTranspose_eq_firstJet
end KnotHolonomy.ContractRevision20261029.ActualEndTestTransposeFirstJet
end
