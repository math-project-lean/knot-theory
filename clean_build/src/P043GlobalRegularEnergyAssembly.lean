import P043GlobalRegularGeometryAssembly
import P043GlobalIncomingInverseOperator
import P043GlobalParallelInverse
import P043GlobalCoefficientComposition
import P043GlobalPointDifferentiationAssembly
import P043GlobalCoefficientInverse
import P043OriginalIncomingPhysicalFibre

/-! Preserved helper: P043GlobalIncomingRegularCoefficient. -/
section P043GlobalRegularEnergyAssemblyPart1


/-! The actual regular incoming inverse colour satisfies the original
reference coefficient law. The original end frame and P012 parallel
frame are differentiated and their intermediate connection cancels. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularCoefficient
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeProductEndAdjointFrame PositiveWeightSupply
open Geometry.GG26CanonicalFibre P037OriginalFlat P026Ordinary Geometry.P012IncomingFrame
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderRegular P043GlobalIncomingRegularGauge
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d)
local notation "J" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (D : PartialDiffeomorph J (𝓡 4) (UnitS3×ℝ) (Model 4) ∞)
  (z0 : Model 4) (hp0 : D.symm z0∈active)
local notation "κ" => chart D z0 hp0
local notation "P" => physicalPoint x d n S D z0 hp0
local notation "R" => referenceAlong x d tau D z0 hp0

def originalCoefficient (z : Model 4) : Model 4→L[ℝ]AdjointModel→L[ℝ]AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P z)).comp
    (mfderiv (𝓡 4) (𝓡 4) P z)

set_option maxHeartbeats 1200000 in
theorem coefficient (aEnd : physicalEndOpen S.completion false)
    (z : Model 4) (hz : z∈(κ).source)
    (ht : 1<actualAttachedTime d.disk (P z).val) (v : Model 4) (a : AdjointModel) :
    fderiv ℝ (colour x d n S hS hAb anchor hR tau D z0 hp0) z v a=
      colour x d n S hS hAb anchor hR tau D z0 hp0 z
        (originalCoefficient x d n S D z0 hp0 z v a) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let K : Model 4→AdjointModel→L[ℝ]AdjointModel := fun y=>frameOperator x d S hS anchor hR hAb (R y)
  let KI : Model 4→AdjointModel→L[ℝ]AdjointModel := fun y=>inverseOperator x d S hS anchor hR hAb (R y)
  let F : Model 4→AdjointModel→L[ℝ]AdjointModel := fun y=>
    (actualGlobalToEndFrame S.bundle false (P y)).toContinuousLinearEquiv.toContinuousLinearMap
  let E := (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap
  let G : Model 4→AdjointModel→L[ℝ]V0 := fun y=>E.comp (KI y)
  let C : Model 4→Model 4→L[ℝ]AdjointModel→L[ℝ]AdjointModel :=
    originalCoefficient x d n S D z0 hp0
  let boundaryMatrixAlong (y : Model 4) :
      Model 4→L[ℝ]KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
    ((S.boundary false).val (endBoundary S.completion false aEnd (P y))).comp
      ((mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion false aEnd) (P y)).comp
        (mfderiv (𝓡 4) (𝓡 4) P y))
  let boundaryLieAlong (y : Model 4) :
      Model 4→ₗ[ℝ]↥(KnotHolonomy.Analysis.SU2AngularConnection.su2) :=
    { toFun := fun u=>⟨boundaryMatrixAlong y u,
        (S.boundary false).property.1 (endBoundary S.completion false aEnd (P y))
          (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion false aEnd) (P y)
            (mfderiv (𝓡 4) (𝓡 4) P y u))⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        exact (boundaryMatrixAlong y).map_add u v
      map_smul' := by
        intro c u
        apply Subtype.ext
        exact (boundaryMatrixAlong y).map_smul c u }
  let endModelLinear : ↥(KnotHolonomy.Analysis.SU2AngularConnection.su2)→ₗ[ℝ]
      (AdjointModel→L[ℝ]AdjointModel) :=
    { toFun := KnotHolonomy.ContractRevision20261110.SourceActualTwoCapFrameConnection.actualEndModelCoefficient
      map_add' := by
        intro A B
        simp only [KnotHolonomy.ContractRevision20261110.SourceActualTwoCapFrameConnection.actualEndModelCoefficient,
          KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.adjoint,
          map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
        apply ContinuousLinearMap.ext
        intro b
        simp only [ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply, add_apply, map_add]
      map_smul' := by
        intro c A
        simp only [KnotHolonomy.ContractRevision20261110.SourceActualTwoCapFrameConnection.actualEndModelCoefficient,
          KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.adjoint,
          map_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
          RingHom.id_apply]
        apply ContinuousLinearMap.ext
        intro b
        simp only [ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, smul_apply, map_smul,
          RingHom.id_apply] }
  let B : Model 4→Model 4→L[ℝ]AdjointModel→L[ℝ]AdjointModel := fun y=>
    ({ toFun := fun u=>
        actualEndBoundaryCoefficient (G:=S.completion) S.boundary false aEnd (P y)
          (mfderiv (𝓡 4) (𝓡 4) P y u)
       map_add' := by
        intro u v
        change endModelLinear (boundaryLieAlong y (u+v))=
          endModelLinear (boundaryLieAlong y u)+endModelLinear (boundaryLieAlong y v)
        exact (endModelLinear.comp (boundaryLieAlong y)).map_add u v
       map_smul' := by
        intro c u
        change endModelLinear (boundaryLieAlong y (c • u))=
          c • endModelLinear (boundaryLieAlong y u)
        exact (endModelLinear.comp (boundaryLieAlong y)).map_smul c u } :
      Model 4→ₗ[ℝ](AdjointModel→L[ℝ]AdjointModel)).toContinuousLinearMap
  have hr := (referenceAlong_smooth x d tau D z0 hp0).contMDiffAt ((κ).open_source.mem_nhds hz)
  have hP := (physicalPoint_smooth x d n S D z0 hp0).contMDiffAt ((κ).open_source.mem_nhds hz)
  have hK : DifferentiableAt ℝ K z :=
    (((frameOperator_smooth x d S hS anchor hR hAb).contMDiffAt.comp z hr).contDiffAt).differentiableAt (by simp)
  have hKI : DifferentiableAt ℝ KI z :=
    (((inverseOperator_smooth x d S hS anchor hR hAb).contMDiffAt.comp z hr).contDiffAt).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F z :=
    (((actualGlobalToEndFrame_smoothAt S.bundle S.adjoint false (P z)
      (point_mem x d n S ((κ) z))).comp z hP).contDiffAt).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G z := (differentiableAt_const (𝕜:=ℝ) (x:=z) E).clm_comp hKI
  have hKIP (u : Model 4) (b : AdjointModel) : fderiv ℝ KI z u b=KI z (B z u b) := by
    apply P043GlobalParallelInverse.inverse_coefficient K KI B z hK hKI
    · exact Eventually.of_forall (fun y b=>P043GlobalIncomingInverseOperator.inverse_frame
        x d S hS anchor hR hAb (R y) b)
    · exact fun b=>P043GlobalIncomingInverseOperator.frame_inverse x d S hS anchor hR hAb (R z) b
    · intro u b
      exact gauge_parallel x d n S hS hAb anchor hR tau D z0 hp0 aEnd z hz u b
  have hFP (u : Model 4) (b : AdjointModel) :
      fderiv ℝ F z u b+B z u (F z b)=F z (C z u b) := by
    have H := actualGlobalToEndFrame_referencePDE_along S.bundle S.adjoint S.reference S.nativeAdjoint
      S.boundary hS.ends false aEnd P z (point_mem x d n S ((κ) z)) ht hP u b
    have hEv := hF.hasFDerivAt.clm_apply (hasFDerivAt_const b z)
    have he : fderiv ℝ (fun y=>F y b) z u=fderiv ℝ F z u b := by
      have he := congrArg (fun L : Model 4→L[ℝ]AdjointModel=>L u) hEv.fderiv
      simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add] using he
    change fderiv ℝ (fun y=>F y b) z u+B z u (F z b)=F z (C z u b) at H
    exact (congrArg (fun q : AdjointModel=>q+B z u (F z b)) he).symm.trans H
  have hGP (u : Model 4) (b : AdjointModel) : fderiv ℝ G z u b=G z (B z u b) := by
    letI : NormedAddCommGroup (AdjointModel→L[ℝ]V0) :=
      ContinuousLinearMap.toNormedAddCommGroup
        (E:=AdjointModel) (F:=V0) (σ₁₂:=RingHom.id ℝ)
    let postE : (AdjointModel→L[ℝ]AdjointModel) →L[ℝ] (AdjointModel→L[ℝ]V0) :=
      ContinuousLinearMap.compL ℝ AdjointModel AdjointModel V0 E
    have hDeriv : HasFDerivAt G (postE.comp (fderiv ℝ KI z)) z :=
      postE.hasFDerivAt.comp z hKI.hasFDerivAt
    have he : fderiv ℝ G z u b=E (fderiv ℝ KI z u b) :=
      congrArg (fun H : Model 4→L[ℝ]AdjointModel→L[ℝ]V0=>H u b) hDeriv.fderiv
    exact he.trans (congrArg E (hKIP u b))
  have H := P043GlobalCoefficientComposition.coefficient F G C B z hF hG hFP hGP v a
  have he : colour x d n S hS hAb anchor hR tau D z0 hp0=(fun y=>(G y).comp (F y)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro b
    rfl
  exact (congrArg
    (fun Cfun : Model 4→AdjointModel→L[ℝ]V0=>fderiv ℝ Cfun z v a) he).trans
      (H.trans (congrArg
        (fun Cfun : Model 4→AdjointModel→L[ℝ]V0=>Cfun z (C z v a)) he.symm))

#print axioms coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularCoefficient

end
end P043GlobalRegularEnergyAssemblyPart1

/-! Preserved helper: P043GlobalOutgoingRegularEnergy. -/
section P043GlobalRegularEnergyAssemblyPart2

/-! Exact all-rank original physical energy in the actual positive
outgoing cylinder chart on its full deep regular region. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingRegularEnergy
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037OriginalProduct P037ActualNative P037NativeAtlas
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingCylinderRegular
open P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "A" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "g" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (i : (OutgoingChartIndex x d n hn×ℝ)×Bool) (z0 : Model 4)
  (hp0 :
    ((P043OutgoingCylinderAtlas.oldCharts x d n hn i).toPartialEquiv.invFun z0 :
      (Geometry.GG41Original.OutgoingBoundary x d n)×ℝ)∈active x d n)
local notation "κ" => P043OriginalOutgoingCylinderRegular.chart x d n (C i) z0 hp0
local notation "P" => P043OriginalOutgoingCylinderRegular.physicalPoint x d n S (C i) z0 hp0
local notation "L" => P043GlobalOutgoingRegularFrame.frame x d n S hS hAb anchor (C i) z0 hp0
local notation "colour0" => P043OriginalOutgoingCylinderRegular.colour x d n S hS hAb anchor (C i) z0 hp0

def domain : Set E4 := (κ).source∩κ⁻¹' {p : active x d n | 1<p.val.2}

theorem domain_open : IsOpen (domain x d n hn i z0 hp0) :=
  (κ).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (κ).open_source
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))
local notation "U" => domain x d n hn i z0 hp0
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

def raw (z : E4) : NativeOrdered 4 r V0 :=
  (colour0 z).compContinuousMultilinearMap
    (KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R s) P z)

include pos in
theorem raw_smooth : ContDiffOn ℝ ∞ (raw x d n S hS hAb anchor hn i z0 hp0 R s) U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hT := KnotHolonomy.P043OriginalRegularTensor.ordered_smooth S
    (physicalTensor S R s) (physicalTensor_smooth S R s) P (κ).source (κ).open_source
    (physicalPoint_smooth x d n S (C i) z0 hp0)
  have hC := colour_smooth x d n S hS hAb anchor pos (C i) z0 hp0
  exact (KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hC hT).mono inter_subset_left

theorem raw_read (z : E4) (v : Fin r→E4) :
    L z (raw x d n S hS hAb anchor hn i z0 hp0 R s z v)=
      KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R s) P z v := by
  change L z (colour0 z (KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R s) P z v))=_
  rw [←P043GlobalOutgoingRegularFrame.frame_symm_read x d n S hS hAb anchor (C i) z0 hp0 z]
  exact (L z).apply_symm_apply _

include pos in
theorem raw_energy (m : ℕ) (z : E4) (hz : z∈U) :
    jetEnergy (P026LC.nativeLC A g i) (0 : E4→E4→L[ℝ]V0→L[ℝ]V0)
      (raw x d n S hS hAb anchor hn i z0 hp0 R s) m
      (Geometry.GG37.nativeMetricFrame A g i z) z=
      nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS) s m
        (.inr (P z)) (regularCenter S (P z)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact P043GlobalOriginalPointEnergy.raw_energy S hS J C cv g i P U (domain_open x d n hn i z0 hp0)
    (fun _ h=>h.1.1) ((physicalPoint_smooth x d n S (C i) z0 hp0).mono inter_subset_left)
    (fun y hy=>P043GlobalOutgoingRegularMetric.metric x d n S hS hn anchor B i z0 hp0 y hy.1 hy.2)
    L ((P043GlobalOutgoingRegularFrame.frame_smooth x d n S hS hAb pos anchor (C i) z0 hp0).mono inter_subset_left)
    (fun y hy v a=>P043GlobalOutgoingRegularFrame.parallel x d n S hS hAb pos anchor (C i) z0 hp0 y hy.1 hy.2 v a)
    R s (raw x d n S hS hAb anchor hn i z0 hp0 R s)
    (raw_smooth x d n S hS hAb pos anchor hn i z0 hp0 R s)
    (fun y _ v=>raw_read x d n S hS hAb anchor hn i z0 hp0 R s y v) m z hz

#print axioms raw_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingRegularEnergy

end
end P043GlobalRegularEnergyAssemblyPart2

/-! Preserved helper: P043GlobalIncomingRegularFrame. -/
section P043GlobalRegularEnergyAssemblyPart3


/-! The exact inverse incoming regular colour is a smooth pointwise
isometry parallel for the original reference connection on the full deep
end. The equation follows from the actual P012 gauge, not a new premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeProductEndAdjointFrame PositiveWeightSupply
open Geometry.GG26CanonicalFibre P037OriginalFlat P026Ordinary
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderRegular
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d)
local notation "J" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (D : PartialDiffeomorph J (𝓡 4) (UnitS3×ℝ) (Model 4) ∞)
  (z0 : Model 4) (hp0 : D.symm z0∈active)
local notation "κ" => chart D z0 hp0
local notation "P" => physicalPoint x d n S D z0 hp0
local notation "colour0" => colour x d n S hS hAb anchor hR tau D z0 hp0

def frame (z : Model 4) : V0≃ₗᵢ[ℝ]AdjointModel :=
  ((actualGlobalToEndFrame S.bundle false (P z)).trans
    ((P043OriginalIncomingPhysicalFibre.gaugeInverse x d n S hS hAb anchor hR
      (reference x d tau ((κ) z))).trans (initialFrame S hS hAb anchor))).symm
local notation "L" => frame x d n S hS hAb anchor hR tau D z0 hp0
local notation "LF" => (fun z=>(L z).toContinuousLinearEquiv.toContinuousLinearMap)

theorem frame_symm_read (z : Model 4) :
    (L z).symm.toContinuousLinearEquiv.toContinuousLinearMap=colour0 z := by
  apply ContinuousLinearMap.ext
  intro v
  change initialFrame S hS hAb anchor
    (P043OriginalIncomingPhysicalFibre.gaugeInverse x d n S hS hAb anchor hR
      (reference x d tau ((κ) z)) (actualGlobalToEndFrame S.bundle false (P z) v))=_
  rw [P043OriginalIncomingPhysicalFibre.gaugeInverse_read]
  rfl

theorem frame_read (z : Model 4) : LF z=(colour0 z).inverse := by
  rw [←frame_symm_read x d n S hS hAb anchor hR tau D z0 hp0 z,
    ContinuousLinearMap.inverse_equiv]
  rfl

theorem frame_smooth : ContDiffOn ℝ ∞ LF (κ).source := by
  have hF := colour_smooth x d n S hS hAb anchor hR tau D z0 hp0
  have he : LF=(fun z=>(colour0 z).inverse) :=
    funext (frame_read x d n S hS hAb anchor hR tau D z0 hp0)
  rw [he]
  intro z hz
  have hinv : (colour0 z).IsInvertible :=
    ⟨(L z).symm.toContinuousLinearEquiv,frame_symm_read x d n S hS hAb anchor hR tau D z0 hp0 z⟩
  exact hinv.contDiffAt_map_inverse.comp_contDiffWithinAt z (hF z hz)

theorem parallel (z : Model 4) (hz : z∈(κ).source)
    (ht : 1<actualAttachedTime d.disk (P z).val) (v : Model 4) (b : V0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    fderiv ℝ LF z v b+
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v) (L z b)=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let A := P043GlobalIncomingRegularCoefficient.originalCoefficient x d n S D z0 hp0
  let aEnd : physicalEndOpen S.completion false := ⟨P z,point_mem x d n S ((κ) z)⟩
  have hF := ((colour_smooth x d n S hS hAb anchor hR tau D z0 hp0).contDiffAt
    ((κ).open_source.mem_nhds hz)).differentiableAt (by simp)
  have hL := ((frame_smooth x d n S hS hAb anchor hR tau D z0 hp0).contDiffAt
    ((κ).open_source.mem_nhds hz)).differentiableAt (by simp)
  apply P043GlobalCoefficientInverse.inverse_parallel_clm colour0 LF A z hF hL
  · intro a
    rw [←frame_symm_read x d n S hS hAb anchor hR tau D z0 hp0 z]
    exact (L z).apply_symm_apply a
  · apply Eventually.of_forall
    intro y a
    rw [←frame_symm_read x d n S hS hAb anchor hR tau D z0 hp0 y]
    exact (L y).symm_apply_apply a
  · intro u a
    exact P043GlobalIncomingRegularCoefficient.coefficient x d n S hS hAb anchor hR tau
      D z0 hp0 aEnd z hz ht u a

#print axioms frame_smooth
#print axioms parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularFrame

end
end P043GlobalRegularEnergyAssemblyPart3

/-! Preserved helper: P043GlobalIncomingRegularEnergy. -/
section P043GlobalRegularEnergyAssemblyPart4


/-! Literal all-rank original-to-incoming-cylinder local energy on the
entire regular deep end. Both metric and reference-frame equations are
supplied from the preserved original geometry. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG26CanonicalFibre
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalFlat P037OriginalProduct P037ActualNative P037NativeAtlas
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderRegular
open P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "A" => P037ProductOriented.incomingCylinderAtlas
local notation "g" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (i : (KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original.IncomingChartIndex×ℝ)×Bool) (z0 : Model 4) (hp0 : (C i).symm z0∈active)
local notation "κ" => chart (C i) z0 hp0
local notation "P" => physicalPoint x d n S (C i) z0 hp0
local notation "L" => P043GlobalIncomingRegularFrame.frame x d n S hS hAb anchor hR tau (C i) z0 hp0
local notation "colour0" => colour x d n S hS hAb anchor hR tau (C i) z0 hp0

def domain : Set E4 := (κ).source∩κ⁻¹' {p : active | 1<p.val.2}

theorem domain_open : IsOpen (domain i z0 hp0) :=
  (κ).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (κ).open_source
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))
local notation "U" => domain i z0 hp0

variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OriginalCore S r R)

def raw (z : E4) : NativeOrdered 4 r V0 :=
  (colour0 z).compContinuousMultilinearMap
    (KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R s) P z)

theorem raw_smooth : ContDiffOn ℝ ∞ (raw x d n S hS hAb anchor hR tau i z0 hp0 R s) U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hT := KnotHolonomy.P043OriginalRegularTensor.ordered_smooth S
    (physicalTensor S R s) (physicalTensor_smooth S R s) P (κ).source (κ).open_source
    (physicalPoint_smooth x d n S (C i) z0 hp0)
  have hC := colour_smooth x d n S hS hAb anchor hR tau (C i) z0 hp0
  exact (KnotHolonomy.P043RotationTensorPostSmooth.post_smooth hC hT).mono inter_subset_left

theorem raw_read (z : E4) (v : Fin r→E4) :
    L z (raw x d n S hS hAb anchor hR tau i z0 hp0 R s z v)=
      KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R s) P z v := by
  change L z (colour0 z (KnotHolonomy.P043OriginalRegularTensor.value S (physicalTensor S R s) P z v))=_
  rw [←P043GlobalIncomingRegularFrame.frame_symm_read x d n S hS hAb anchor hR tau (C i) z0 hp0 z]
  exact (L z).apply_symm_apply _

theorem raw_energy (m : ℕ) (z : E4) (hz : z∈U) :
    jetEnergy (P026LC.nativeLC A g i) (0 : E4→E4→L[ℝ]V0→L[ℝ]V0)
      (raw x d n S hS hAb anchor hR tau i z0 hp0 R s) m
      (Geometry.GG37.nativeMetricFrame A g i z) z=
      nativeJetEnergy (originalNativeConnection S hS) (originalNativeMetric S hS) s m
        (.inr (P z)) (regularCenter S (P z)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact P043GlobalOriginalPointEnergy.raw_energy S hS J C cv g i P U (domain_open i z0 hp0)
    (fun _ h=>h.1.1) ((physicalPoint_smooth x d n S (C i) z0 hp0).mono inter_subset_left)
    (fun y hy=>P043GlobalIncomingRegularMetric.metric x d n S hS hn i z0 hp0 y hy.1 hy.2)
    L ((P043GlobalIncomingRegularFrame.frame_smooth x d n S hS hAb anchor hR tau (C i) z0 hp0).mono inter_subset_left)
    (fun y hy v a=>P043GlobalIncomingRegularFrame.parallel x d n S hS hAb anchor hR tau (C i) z0 hp0 y hy.1
      (by rw [P043GlobalIncomingRegularMetric.clock x d n S i z0 hp0 y];exact hy.2) v a)
    R s (raw x d n S hS hAb anchor hR tau i z0 hp0 R s)
    (raw_smooth x d n S hS hAb anchor hR tau i z0 hp0 R s)
    (fun y _ v=>raw_read x d n S hS hAb anchor hR tau i z0 hp0 R s y v) m z hz

#print axioms raw_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingRegularEnergy

end
end P043GlobalRegularEnergyAssemblyPart4
