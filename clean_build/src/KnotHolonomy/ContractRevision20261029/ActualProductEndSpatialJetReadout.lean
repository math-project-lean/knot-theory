import KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialSplitting
import KnotHolonomy.ContractRevision20261029.ActualBoundaryScalarTrace
import KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
import KnotHolonomy.ContractRevision20261020.NativeProductEndCartan

/-! The SAME actual physical first jet, including its LC correction, read
in the original boundary Hilbert frame. The spatial connection and native
boundary connection identities are derived from the retained product metric
and original EndReferenceCondition. No replacement one-form is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialJetReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeProductEndCartan NativeProductEndElectricForm NativeProductEndAdjointFrame
open NativeProductEndHilbertConnection NativeProductEndHilbertSpatial NativeEndTranslation
open NativeEndParameterGeometry NativeReferenceCurvatureFromSolution
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open ActualBoundaryConeMetric ActualBoundaryCoordinateConnection ActualBoundaryRaisedCoordinates
open ActualBoundaryScalarTrace ActualProductEndSpatialConnection ActualProductEndSpatialSplitting

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- Exact physical first-jet readout on arbitrary original smooth spatial
fields, with the actual original boundary LC term. -/
theorem actualProductEndSpatialJet_readout_fields (side : Bool)
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X Y : (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) y)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y,X y⟩ : TangentBundle (𝓡 3) _)))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle (𝓡 3) _))) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    let alpha := nativeProductEndSpatialSmoothOneForm G E J a ha side t
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
        ![nativeProductEndSpatialLift (G := G) side (x.val,t) hp (X x),
          nativeProductEndSpatialLift (G := G) side (x.val,t) hp (Y x)]) =
      hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
        (fun y => alpha y (Y y)) x (X x) -
      alpha x (leviCivitaFormula
        (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hD.1.ne')) Y X x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint G side t x
  let anchor : physicalEndOpen G side := ⟨q,⟨(x.val,t),rfl⟩⟩
  let LX := actualBoundarySpatialLift G side anchor X
  let LY := actualBoundarySpatialLift G side anchor Y
  obtain ⟨Z,hZ,heZ⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun p => (X p.1,0)) (nativeProductEndLeftLift_contMDiff side X hX) q ⟨(x.val,t),rfl⟩
  obtain ⟨W,hW,heW⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun p => (Y p.1,0)) (nativeProductEndLeftLift_contMDiff side Y hY) q ⟨(x.val,t),rfl⟩
  have hZq : Z q = nativeProductEndSpatialLift (G := G) side (x.val,t) hp (X x) :=
    heZ.self_of_nhds.trans (nativeProductEndLeftPushforward_atSlice side anchor X t x)
  have hWq : W q = nativeProductEndSpatialLift (G := G) side (x.val,t) hp (Y x) :=
    heW.self_of_nhds.trans (nativeProductEndLeftPushforward_atSlice side anchor Y t x)
  have hLC : leviCivitaFormula D.metric W Z q =
      nativeProductEndSpatialLift (G := G) side (x.val,t) hp
        (leviCivitaFormula (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hD.1.ne')) Y X x) := by
    calc
      _ = leviCivitaFormula D.metric LY LX q :=
        nativeLeviCivita_germ_congr D.metric W LY Z LX q heW heZ
      _ = mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) (x,t)
          (leviCivitaFormula (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hD.1.ne')) Y X x,0) :=
        actualProductEnd_spatialLC G nu D hD side anchor X Y hX hY (x,t) ht
      _ = _ := by
        rw [nativeProductEndPoint_mfderiv,nativeProductEndSpatialLift_apply]
        rfl
  let TY : Section E := fun y => oneFormLinear a y (W y)
  have hTY : SmoothSection E J TY := originalOneForm_contraction_smooth E J a ha W hW
  have hgY := nativeProductEndContraction_slice_germ E side a anchor Y W t x heW
  have hDY := nativeProductEndHilbertConnection_spatial E J Aref Dref B hA
    side TY hTY t ht x (X x)
  dsimp only at hDY
  rw [nativeBoundaryHilbertConnection_germ B side _ _ x hgY (X x)] at hDY
  have hj := congrArg (nativeProductEndHilbertFrame E side (x.val,t) hp)
    (actualFirstJetTensor_on_fields AdjointModel D.metric Dref.val
      ASDDomains.coefficientBasis a ha Z W q
      ((hZ q).mdifferentiableAt (by simp)) ((hW q).mdifferentiableAt (by simp)))
  have hj' : nativeProductEndHilbertFrame E side (x.val,t) hp
      (actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q ![Z q,W q]) =
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (Dref.val TY q (Z q) - oneFormLinear a q (leviCivitaFormula D.metric W Z q)) := by
    simpa only [TY,oneFormLinear_apply] using hj
  rw [map_sub,hZq,hWq,hLC] at hj'
  exact hj'.trans (congrArg₂ (fun u v : SU2HilbertTrace.HilbertSU2 => u-v) hDY rfl)

include hA in
/-- The original scalar boundary divergence is the original physical
first-jet contraction on the SAME actual time slice. -/
theorem actualProductEndSpatialJet_scalar_block (z₀ : Circle) (side : Bool)
    (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    let alpha := nativeProductEndSpatialSmoothOneForm G E J a ha side t
    let cov := hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (B side).val (B side).property.1 (B side).property.2
    coneSmoothCoordinateDivergence (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hD.1.ne') z₀ cov hcov alpha x =
      ∑ i : Fin 3, ∑ j : Fin 3,
        actualBoundaryRaisedGram (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ x i j •
          nativeProductEndHilbertFrame E side (x.val,t) hp
            (actualFirstJetTensor AdjointModel D.metric Dref.val ASDDomains.coefficientBasis a q
              ![nativeProductEndSpatialLift (G := G) side (x.val,t) hp
                  (actualBoundaryCoordinateField (ASDGeometry.endKnot (K := K) side) z₀ i x),
                nativeProductEndSpatialLift (G := G) side (x.val,t) hp
                  (actualBoundaryCoordinateField (ASDGeometry.endKnot (K := K) side) z₀ j x)]) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  rw [actualBoundaryCoordinateDivergence_LCTrace]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun w : SU2HilbertTrace.HilbertSU2 =>
    actualBoundaryRaisedGram (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z₀ x i j • w)
  exact (actualProductEndSpatialJet_readout_fields E J nu D hD Aref Dref B hA side a ha t ht x
    (actualBoundaryCoordinateField _ z₀ i) (actualBoundaryCoordinateField _ z₀ j)
    (complementCoordinateFrame_contMDiff _ z₀ (Pi.single i 1))
    (complementCoordinateFrame_contMDiff _ z₀ (Pi.single j 1))).symm

#print axioms actualProductEndSpatialJet_readout_fields
#print axioms actualProductEndSpatialJet_scalar_block
end KnotHolonomy.ContractRevision20261029.ActualProductEndSpatialJetReadout
end
