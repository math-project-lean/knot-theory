import KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
import KnotHolonomy.ContractRevision20261020.NativeProductEndCartan

/-!
The actual mixed exterior row in the SAME retained boundary Hilbert
frame. Both component functions are contractions of one physical a with
the actual product fields. The reference term in the time direction
vanishes by the original EndReferenceCondition; the spatial term retains
the complete original boundary connection B.

Global smooth tests with the same germs are constructed internally.
There is no temporal-gauge, NormalForm, separate scalar witness, or new
Raw premise. This smooth-core pointwise row does not establish a measure
unitary, graph equality, or all four completed rows. SOURCE-ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndFields NativeProductEndInverse NativeProductEndSmoothOneForm
open NativeProductEndCartan NativeProductEndElectricForm NativeProductEndAdjointFrame
open NativeProductEndHilbertConnection NativeProductEndHilbertSpatial
open NativeEndReferenceCalculus NativeEndParameterGeometry NativeReferenceCurvatureFromSolution
open NativeEndTranslation
open ActualProductEndTimeField

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- The same physical section germ has the same actual end readout germ.
No smoothness of either totalized section away from the germ is required. -/
theorem actualHilbertSection_germ (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (T U : Section E)
    (hTU : ∀ᶠ q in 𝓝 (ASDGeometry.endPoint G side p hp), T q = U q) :
    nativeProductEndHilbertSection E side T =ᶠ[𝓝 p]
      nativeProductEndHilbertSection E side U := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  have hb := (endBaseExtension_contMDiffAt (G := G) side q p hp).continuousAt.tendsto
  rw [endBaseExtension_apply (G := G) side q p hp] at hb
  have hc := hb.eventually hTU
  filter_upwards [hc,(endSource (G := G) side).isOpen.mem_nhds hp] with r hr hrsource
  have hroff : ASDGeometry.openEndMap (d := d) side r ∉ range (Completion.surfaceMap d) := hrsource
  rw [endBaseExtension_apply (G := G) side q r hroff] at hr
  rw [nativeProductEndHilbertSection_apply E side T r hroff,
    nativeProductEndHilbertSection_apply E side U r hroff,hr]

/-- Restrict the same physical germ to the same actual time slice. -/
theorem actualHilbertSlice_germ (side : Bool)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (T U : Section E)
    (hTU : ∀ᶠ q in 𝓝 (nativeProductEndSlicePoint G side t x), T q = U q) :
    nativeProductEndHilbertSlice E side T t =ᶠ[𝓝 x]
      nativeProductEndHilbertSlice E side U t := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  have h := actualHilbertSection_germ E side (x.val,t) hp T U hTU
  have hi : ContinuousAt (fun y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) => (y.val,t)) x :=
    continuous_subtype_val.continuousAt.prodMk continuousAt_const
  exact hi h

def actualTimeContraction (side : Bool) (anchor : physicalEndOpen G side)
    (a : CovariantTensor E 1) : Section E :=
  fun q => oneFormLinear a q (actualOutwardTimeField G side anchor q)

def actualSpatialContraction (side : Bool) (anchor : physicalEndOpen G side)
    (a : CovariantTensor E 1)
    (Y : (x : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) x) : Section E :=
  fun q => oneFormLinear a q
    (nativeProductEndPushforward G side anchor (fun p => (Y p.1,0)) q)

variable (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- The actual Cartan row is time differentiation of the same spatial
component minus the actual B derivative of the same time component. -/
theorem actualProductEndCartan_mixed_readout (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (Y : (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) y)
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle (𝓡 3) _))) :
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (nativeCartanForm E J Aref Dref a ha q
        ![ASDGeometry.endVector G side (x.val,t) hp (0,1),
          nativeProductEndSpatialLift (G := G) side (x.val,t) hp (Y x)]) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a Y))
        (x.val,t) (0,1) -
      hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
        (nativeProductEndHilbertSlice E side (actualTimeContraction E side anchor a) t) x (Y x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint G side t x
  obtain ⟨Z,hZ,heZ⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun _ => (0,1)) (actualProductEndTimeLift_contMDiff (K := K) side) q ⟨(x.val,t),rfl⟩
  obtain ⟨W,hW,heW⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun p => (Y p.1,0)) (nativeProductEndLeftLift_contMDiff side Y hY) q ⟨(x.val,t),rfl⟩
  have hZq : Z q = ASDGeometry.endVector G side (x.val,t) hp (0,1) :=
    heZ.self_of_nhds.trans (actualOutwardTimeField_atPoint G side anchor (x,t))
  have hWq : W q = nativeProductEndSpatialLift (G := G) side (x.val,t) hp (Y x) :=
    heW.self_of_nhds.trans (nativeProductEndLeftPushforward_atSlice side anchor Y t x)
  have hbr : _root_.VectorField.mlieBracket (𝓡 4) Z W q = 0 := by
    rw [heZ.mlieBracket_vectorField_eq heW,_root_.VectorField.mlieBracket_swap_apply]
    exact neg_eq_zero.mpr (actualSpatial_time_bracket_zero G side anchor Y hY (x,t))
  let TZ : Section E := fun r => oneFormLinear a r (Z r)
  let TW : Section E := fun r => oneFormLinear a r (W r)
  have hTZ : SmoothSection E J TZ := originalOneForm_contraction_smooth E J a ha Z hZ
  have hTW : SmoothSection E J TW := originalOneForm_contraction_smooth E J a ha W hW
  have hgZ : ∀ᶠ r in 𝓝 q, TZ r = actualTimeContraction E side anchor a r := by
    filter_upwards [heZ] with r hr
    exact congrArg (oneFormLinear a r) hr
  have hgW : ∀ᶠ r in 𝓝 q, TW r = actualSpatialContraction E side anchor a Y r := by
    filter_upwards [heW] with r hr
    exact congrArg (oneFormLinear a r) hr
  have htimeGerm := actualHilbertSection_germ E side (x.val,t) hp TW
    (actualSpatialContraction E side anchor a Y) hgW
  have htimeD : mvfderiv Completion.ambientEndModel
      (nativeProductEndHilbertSection E side TW) (x.val,t) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a Y))
        (x.val,t) := htimeGerm.mfderiv_eq
  have hspaceGerm := actualHilbertSlice_germ E side t x TZ
    (actualTimeContraction E side anchor a) hgZ
  have hDT := nativeProductEndHilbertConnection_time E J Aref Dref B hA side TW hTW
    (x.val,t) hp ht
  have hDX := nativeProductEndHilbertConnection_spatial E J Aref Dref B hA side TZ hTZ
    t ht x (Y x)
  dsimp only at hDT hDX
  rw [htimeD] at hDT
  rw [nativeBoundaryHilbertConnection_germ B side _ _ x hspaceGerm (Y x)] at hDX
  have hC := congrArg (nativeProductEndHilbertFrame E side (x.val,t) hp)
    (nativeCartanForm_apply E J Aref Dref a ha Z W hZ hW q)
  change nativeProductEndHilbertFrame E side (x.val,t) hp
      (nativeCartanForm E J Aref Dref a ha q ![Z q,W q]) =
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (Dref.val TW q (Z q) - Dref.val TZ q (W q) -
        oneFormLinear a q (_root_.VectorField.mlieBracket (𝓡 4) Z W q)) at hC
  rw [hbr,map_zero,sub_zero,map_sub,hZq,hWq] at hC
  have hDTq : nativeProductEndHilbertFrame E side (x.val,t) hp
      (Dref.val TW q (ASDGeometry.endVector G side (x.val,t) hp (0,1))) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a Y))
        (x.val,t) (0,1) := hDT
  have hDXq : nativeProductEndHilbertFrame E side (x.val,t) hp
      (Dref.val TZ q (nativeProductEndSpatialLift (G := G) side (x.val,t) hp (Y x))) =
      hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
        (nativeProductEndHilbertSlice E side (actualTimeContraction E side anchor a) t) x (Y x) := hDX
  exact hC.trans (congrArg₂ (fun u v : SU2HilbertTrace.HilbertSU2 => u - v) hDTq hDXq)

include hA Dref g in
/-- The identical mixed row for the actual first-jet reconstruction.
Only its genuine antisymmetrization is used, with the same a throughout. -/
theorem actualProductEndFirstJet_mixed_readout (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (Y : (y : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) → TangentSpace (𝓡 3) y)
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle (𝓡 3) _))) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := nativeProductEndSlicePoint G side t x
    let T := ASDGeometry.endVector G side (x.val,t) hp (0,1)
    let X := nativeProductEndSpatialLift (G := G) side (x.val,t) hp (Y x)
    let da := actualFirstJetTensor AdjointModel g Dref.val ASDDomains.coefficientBasis a
    nativeProductEndHilbertFrame E side (x.val,t) hp (da q ![T,X] - da q ![X,T]) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection E side (actualSpatialContraction E side anchor a Y))
        (x.val,t) (0,1) -
      hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
        (nativeProductEndHilbertSlice E side (actualTimeContraction E side anchor a) t) x (Y x) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have h := actualProductEndCartan_mixed_readout E J Aref Dref B hA side anchor a ha t ht x Y hY
  dsimp only at h ⊢
  rw [nativeCartanForm_eq_firstJet_antisymmetric E J Aref Dref g a ha] at h
  simpa only [antisymmetricDerivative_apply] using h

#print axioms actualHilbertSection_germ
#print axioms actualHilbertSlice_germ
#print axioms actualProductEndCartan_mixed_readout
#print axioms actualProductEndFirstJet_mixed_readout
end KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout
