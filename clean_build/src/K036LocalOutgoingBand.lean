import P053KernelApplication
import K036OutgoingCapSquare
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 5100000
private theorem frame_nested_smul {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (frame : E ≃ₗᵢ[ℝ] G) (a b : ℝ) (v : G) :
    frame (a • b • frame.symm v) = a • b • v := by
  rw [map_smul,map_smul,LinearIsometryEquiv.apply_symm_apply]

section SourceAssemblyPart9

/-! The outgoing original-from-cap mixed identity on its actual open
transition band. The canonical normalized SOURCE, GG24 frame, and real
posting differential are all read literally before cancellation. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 5100000
set_option maxRecDepth 8192
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037OutgoingOriginalCap P037NativeCapArrows P037Postings P037MetricGluing
open P037BandPoints P037FullOriginalCapCenters P026Ordinary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff P043OriginalOutgoingCylinderTensor
open P043RotationNativeCoordinates P043RotationNativeLocalField
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) (delta mu : ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ (CapFilledCarrier x d n) :=
  capFilledIsManifold x d n (NeZero.pos n)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "old" => P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor w.B hS
local notation "J" => OutgoingNativeProductModel
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "IC" => P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26
local notation "OC" => P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Cg" b => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26 (0:IC) b
local notation "GI" => P043OriginalOutgoingPhysicalInverse.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "fZ" => fOutgoing x d n S hn anchor w.B
local notation "gZ" => gOutgoing x d n S hn anchor w.B
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "frame" => initialFrame S hS hAb anchor

set_option maxHeartbeats 3200000 in
theorem backward_cap_regular (b : OC) (q : actual962FullPiece x d n)
    (z0 : E4)
    (hp0 : (P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q).symm z0∈active x d n)
    (z : E4)
    (hz : z∈(P043OriginalOutgoingCylinderRegular.chart x d n
      (P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q) z0 hp0).source)
    (hf : fZ ((P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q).symm z)≠0)
    (v : E4) : letI := CS;
    let L := P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
    let G := P043OriginalOutgoingCylinderRegular.chart x d n L z0 hp0
    regularTensor x d n S hS hAb anchor R1 (Af (Cg b)) (G z)
      (fun _=>mfderiv (𝓡 4) J G z v)=
      fZ (L.symm z) • gZ (L.symm z) •
        localField x d S hS hAb anchor (𝓡 4) C cv (old b) (param q) z (fun _=>v) := by
  letI := CS
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let L := P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
  let G := P043OriginalOutgoingCylinderRegular.chart x d n L z0 hp0
  let i : Normalized809Index x d n S := .inl q
  have hzD := P043OriginalOutgoingCanonicalRead.native_domain x d n S hS hn anchor w q z hz.1
  have hF := P043RotationOutgoingMixedSeam.cutoff_f x d n S hS hn anchor w q z0 hp0 z hz
  have hGcut := P043RotationOutgoingMixedSeam.cutoff_g x d n S hS hn anchor w q z0 hp0 z hz
  have hfC : fC x d n S hn anchor w.B ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)≠0 :=
    fun h => hf (hF.symm.trans h)
  have hCanonical := congrArg (fun T : E4→L[ℝ]AdjointModel => T v)
    (P043RotationCompactInverseCanonicalRead.canonical_read_of_f
      x d n S hS hAb anchor hn w pos hR (Cg b) R1 i z hzD hfC)
  have hData := P043RotationCompactToOriginal.fullData_read
    x d n S hS hAb anchor hn w pos hR (Cg b) i z (fun _=>v)
  have hForward := P043RotationCompactCapsRoundtrip.forward_data_outgoing
    x d n S hS hAb anchor hn w pos hR D26 (0:IC) b q z hzD (fun _=>v)
  let fProj := fC x d n S hn anchor w.B ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)
  let gProj := gC x d n S hn anchor w.B ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)
  let field := localField x d S hS hAb anchor (𝓡 4) C cv (old b) (param q) z (fun _=>v)
  have hNative := P043OriginalOutgoingCanonicalRead.canonical_native
    x d n S hS hn anchor w q z0 hp0 hAb hR pos R1 (Af (Cg b)) z hz v
  have hValue := hCanonical.trans (congrArg (fun a : AdjointModel => fProj • a) (hData.symm.trans hForward))
  p053_kernel_application (hNative.symm.trans
    ((congrArg frame hValue).trans
      ((frame_nested_smul frame fProj gProj field).trans
        (congrArg₂ (fun a c : ℝ => a • c • field) hF hGcut)))) []

theorem backward_cap_native_band (b : OC) (p : active x d n)
    (hf : fZ p.val≠0) (hg : gZ p.val≠0) (v : BoundaryCoord×ℝ) : letI := CS;
    regularTensor x d n S hS hAb anchor R1 (Af (Cg b)) p (fun _=>v)=
      fZ p.val • gZ p.val • tangent x d S hS hAb anchor (𝓡 4) C cv (old b) (F p.val)
        (fun _=>mfderiv J (𝓡 4) F p.val v) := by
  letI := CS
  have hb := P043RotationCylinderTransitionBand.outgoing x d n S hn anchor w.B p.val hf hg
  let a : Y×BandOffset w.B.gamma := (p.val.1,⟨p.val.2-2,by
    change w.B.gamma/3<p.val.2-2 ∧ p.val.2-2<2*w.B.gamma/3
    constructor <;> linarith [hb.1,hb.2]⟩)
  have ha : (a.1,2+a.2.val)=p.val := by
    refine Prod.ext (by rfl) ?_
    change 2+(p.val.2-2)=p.val.2
    ring
  let q := outgoingCenter x d n hn S anchor w.B a
  let L := P043OriginalOutgoingBandParameter.coordinate x d n S hn hS anchor w.B q
  have hpL : p.val∈L.source := by
    let hCenter := (P043OriginalOutgoingBandParameter.coordinate_center x d n S hn hS anchor w.B a).1
    exact Eq.mp (congrArg (fun t => t ∈ L.source) ha) hCenter
  let z := L p.val
  have hzL : z∈L.target := L.map_source hpL
  have hp0 : L.symm z∈active x d n :=
    Eq.mpr (congrArg (fun t => t ∈ active x d n) (L.left_inv hpL)) p.property
  let G := P043OriginalOutgoingCylinderRegular.chart x d n L z hp0
  have hzG : z∈G.source := P043OriginalOutgoingCylinderRegular.chart_mem x d n L z hzL hp0
  have hG : G z=p := by
    apply Subtype.ext
    exact (P043OriginalOutgoingCylinderRegular.chart_read x d n L z hp0 z hzG).trans (L.left_inv hpL)
  have hdG : mfderiv (𝓡 4) J G z (mfderiv J (𝓡 4) L p.val v)=v := by
    let hDeriv := P043OriginalOutgoingCylinderRegular.chart_derivative x d n L z hp0 z hzG
    let hApply := DFunLike.congr_fun hDeriv (mfderiv J (𝓡 4) L p.val v)
    p053_kernel_application (hApply.trans (partial_right_tangent (𝓡 4) J L.symm p.val hpL v)) []
  have hLeft : L.symm z=p.val := L.left_inv hpL
  have hf0 : fZ (L.symm z)≠0 := fun h => hf ((congrArg fZ hLeft).symm.trans h)
  have h := backward_cap_regular x d n S hS hAb pos anchor hn w hR D26 R1 b q z hp0 z hzG hf0
    (mfderiv J (𝓡 4) L p.val v)
  let hSame := congrArg₂ (fun pt : active x d n => fun dir : BoundaryCoord × ℝ =>
    regularTensor x d n S hS hAb anchor R1 (Af (Cg b)) pt (fun _ => dir)) hG hdG
  let hRate := congrArg (fun pt =>
    fZ pt • gZ pt • tangent x d S hS hAb anchor (𝓡 4) C cv (old b) (param q z)
      (fun _ => mfderiv (𝓡 4) (𝓡 4) (param q) z (mfderiv J (𝓡 4) L p.val v))) hLeft
  have hCoordinate : param q z=F p.val :=
    (P043CoreOutgoingBandCoordinates.toCap_coordinate x d n S hn hS anchor w.B q p.val hpL).symm
  have hDerivative :
      (fun _ : Fin 1=>mfderiv (𝓡 4) (𝓡 4) (param q) z (mfderiv J (𝓡 4) L p.val v)) =
      (fun _ : Fin 1=>mfderiv J (𝓡 4) F p.val v) :=
    funext (fun _=>P043CoreOutgoingBandCoordinates.toCap_derivative
      x d n S hn hS anchor w.B q p.val hpL v)
  have hRead := congrArg₂ (fun point : N => fun slots : Fin 1→E4 =>
    fZ p.val • gZ p.val • tangent x d S hS hAb anchor (𝓡 4) C cv (old b) point slots)
    hCoordinate hDerivative
  p053_kernel_application (hSame.symm.trans (h.trans (hRate.trans hRead))) []

set_option maxHeartbeats 6000000 in
theorem original_from_cap_deep_band (b : OC) (p : P043OriginalOutgoingInverseGeometry.deep x d n)
    (hf : fZ p.val≠0) (hg : gZ p.val≠0) (v : Fin 1→Model 4) :
    letI := CS;
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    physicalTensor S R1 (Af (Cg b)) (P043OriginalOutgoingInverseGeometry.posting x d n S p) v=
      physicalTensor S R1 (GI (TZ b)) (P043OriginalOutgoingInverseGeometry.posting x d n S p) v := by
  letI := CS
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let pp := P043OriginalOutgoingInverseGeometry.activePoint x d n p
  let Dp := P043OriginalOutgoingInverseGeometry.derivative x d n hn S hS anchor w.B p
  let vp := Dp.symm (v 0)
  let value := tangent x d S hS hAb anchor (𝓡 4) C cv (old b) (F p.val)
    (fun _ : Fin 1=>mfderiv J (𝓡 4) F p.val vp)
  let frameAt := physicalFrame x d n S hS hAb anchor pp
  let hBand := backward_cap_native_band x d n S hS hAb pos anchor hn w hR D26 R1 b pp hf hg vp
  let hTensor := regularTensor_apply x d n S hS hAb anchor R1 (Af (Cg b)) pp (fun _ => vp)
  let hReframe := congrArg frameAt (hTensor.symm.trans hBand)
  let hLeftRead := frameAt.apply_symm_apply
    (physicalTensor S R1 (Af (Cg b)) (point x d n S pp)
      (fun _ : Fin 1 => mfderiv J (𝓡 4) (point x d n S) pp vp))
  let hScale := (map_smul frameAt (fZ p.val) (gZ p.val • value)).trans
    (congrArg (fun a => fZ p.val • a) (map_smul frameAt (gZ p.val) value))
  let h := hLeftRead.symm.trans (hReframe.trans hScale)
  have hv : (fun _ : Fin 1=>mfderiv J (𝓡 4) (point x d n S) pp vp)=v := by
    funext a
    let hDer := P043OriginalOutgoingInverseGeometry.derivative_read x d n hn S hS anchor w.B p vp
    exact hDer.symm.trans ((Dp.apply_symm_apply (v 0)).trans (congrArg v (Subsingleton.elim 0 a)))
  have hAtSlots := congrArg (fun slots : Fin 1→Model 4 =>
    physicalTensor S R1 (Af (Cg b)) (point x d n S pp) slots) hv
  have hLeft := hAtSlots.symm.trans h
  have hDeep := P043OriginalOutgoingPhysicalInverse.sourceLinear_deep
    x d n S hS hAb pos anchor hn w D26 R1 delta mu (TZ b) p v
  have hCylinder := P043CoreCapCylinderOutgoingFieldRead.toCylinder_tangent
    x d n hn S hS hAb anchor w D26 delta mu delta mu b p.val (fun a=>Dp.symm (v a))
  have hRight := hDeep.trans (congrArg
    (fun a => gZ p.val • physicalFrame x d n S hS hAb anchor pp a) hCylinder)
  have hvp : (fun a=>mfderiv J (𝓡 4) F p.val (Dp.symm (v a)))=
      (fun _ : Fin 1=>mfderiv J (𝓡 4) F p.val vp) := by
    funext a
    exact congrArg (fun b => mfderiv J (𝓡 4) F p.val (Dp.symm b)) (congrArg v (Subsingleton.elim a 0))
  have hSlots := congrArg (fun slots =>
    gZ p.val • physicalFrame x d n S hS hAb anchor pp
      (fZ p.val • tangent x d S hS hAb anchor (𝓡 4) C cv (old b) (F p.val) slots)) hvp
  have hWeight := congrArg (fun a => gZ p.val • a)
    ((physicalFrame x d n S hS hAb anchor pp).map_smul (fZ p.val) value)
  have hOrder := smul_comm (gZ p.val) (fZ p.val)
    (physicalFrame x d n S hS hAb anchor pp value)
  p053_kernel_application (hLeft.trans (hRight.trans (hSlots.trans (hWeight.trans hOrder))).symm) []

#print axioms backward_cap_regular
#print axioms backward_cap_native_band
#print axioms original_from_cap_deep_band
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed

end
end SourceAssemblyPart9

