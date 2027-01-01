import P043OriginalOutgoingInverseCoverageProof
/-! Preserved helper: P043SourceInverseAssembly03. -/
section P043SourceLocalInverseAssemblyPart1

set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043OriginalOutgoingInverseLinearity; exact post-import bytes follow. -/
section SourceAssemblyPart6

/-! Linearity of the actual outgoing SOURCE inverse. Every physical
representative is chosen independently of the input tensor; equality of
the full original cores follows from physical reconstruction injectivity. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseCore
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck P037SameWitness
open P039FlatSignedSource P043RotationNativeCoordinates
open P043OriginalOutgoingInverseGeometry P043OriginalOutgoingInverseTensor
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "base" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

section P043OutgoingInverseTensorLinearityScalarScope
local instance p043OutgoingInverseOrderedCoreSMul {r : ℕ} :
    SMul ℝ (OrderedCore x d S hS hAb anchor J C cv r) :=
  (Submodule.module (OrderedCore x d S hS hAb anchor J C cv r)).toSMul

theorem tensor_add {r : ℕ} (s t : OrderedCore x d S hS hAb anchor J C cv r) :
    tensor x d n S hS hAb anchor hn w.B (s+t)=
      tensor x d n S hS hAb anchor hn w.B s+tensor x d n S hS hAb anchor hn w.B t := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  by_cases h : ∃p : deep x d n,posting x d n S p=q
  · change actualOriginalFrame S.bundle q
      (modelTensor x d n S hS hAb anchor hn w.B (s+t) q v)=
      actualOriginalFrame S.bundle q (modelTensor x d n S hS hAb anchor hn w.B s q v)+
      actualOriginalFrame S.bundle q (modelTensor x d n S hS hAb anchor hn w.B t q v)
    simp only [modelTensor,P043SignedCoverPushforward.descend,dif_pos h,
      P043SignedCoverPushforward.pushed_apply]
    let p : deep x d n := Classical.choose h
    let v' : Fin r→BoundaryCoord×ℝ :=
      fun a=>(derivative x d n hn S hS anchor w.B p).symm (v a)
    let a : ℝ := P043RotationPhysicalCutoff.gOutgoing x d n S hn anchor w.B p.val
    change actualOriginalFrame S.bundle q
        (colour x d n S hS anchor hAb p
          (a • tangent x d S hS hAb anchor J C cv (s+t) p.val v'))=
      actualOriginalFrame S.bundle q
        (colour x d n S hS anchor hAb p
          (a • tangent x d S hS hAb anchor J C cv s p.val v'))+
      actualOriginalFrame S.bundle q
        (colour x d n S hS anchor hAb p
          (a • tangent x d S hS hAb anchor J C cv t p.val v'))
    have hT : tangent x d S hS hAb anchor J C cv (s+t) p.val v'=
        tangent x d S hS hAb anchor J C cv s p.val v'+
          tangent x d S hS hAb anchor J C cv t p.val v' :=
      DFunLike.congr_fun
        (P043RotationNativeSourceLinearity.tangent_add x d S hS hAb anchor J C cv s t p.val) v'
    have hW := (congrArg (fun z : V0=>a•z) hT).trans
      (smul_add a (tangent x d S hS hAb anchor J C cv s p.val v')
        (tangent x d S hS hAb anchor J C cv t p.val v'))
    have hC := (congrArg (colour x d n S hS anchor hAb p) hW).trans
      (map_add (colour x d n S hS anchor hAb p)
        (a • tangent x d S hS hAb anchor J C cv s p.val v')
        (a • tangent x d S hS hAb anchor J C cv t p.val v'))
    exact (congrArg (actualOriginalFrame S.bundle q) hC).trans
      (map_add (actualOriginalFrame S.bundle q)
        (colour x d n S hS anchor hAb p
          (a • tangent x d S hS hAb anchor J C cv s p.val v'))
        (colour x d n S hS anchor hAb p
          (a • tangent x d S hS hAb anchor J C cv t p.val v')))
  · change tensor x d n S hS hAb anchor hn w.B (s+t) q v=
      tensor x d n S hS hAb anchor hn w.B s q v+
        tensor x d n S hS hAb anchor hn w.B t q v
    have hst : tensor x d n S hS hAb anchor hn w.B (s+t) q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hn w.B (s+t) q h) v
    have hs : tensor x d n S hS hAb anchor hn w.B s q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hn w.B s q h) v
    have ht : tensor x d n S hS hAb anchor hn w.B t q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hn w.B t q h) v
    have hsum := (congrArg₂ (fun a b : ASDAdjoint.Fiber S.bundle q=>a+b) hs ht).trans
      (add_zero (0 : ASDAdjoint.Fiber S.bundle q))
    exact hst.trans hsum.symm

theorem tensor_smul {r : ℕ} (c : ℝ) (s : OrderedCore x d S hS hAb anchor J C cv r) :
    tensor x d n S hS hAb anchor hn w.B (c•s)=
      c•tensor x d n S hS hAb anchor hn w.B s := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  by_cases h : ∃p : deep x d n,posting x d n S p=q
  · change actualOriginalFrame S.bundle q
      (modelTensor x d n S hS hAb anchor hn w.B (c•s) q v)=
      c•actualOriginalFrame S.bundle q (modelTensor x d n S hS hAb anchor hn w.B s q v)
    simp only [modelTensor,P043SignedCoverPushforward.descend,dif_pos h,
      P043SignedCoverPushforward.pushed_apply]
    let p : deep x d n := Classical.choose h
    let v' : Fin r→BoundaryCoord×ℝ :=
      fun a=>(derivative x d n hn S hS anchor w.B p).symm (v a)
    let a : ℝ := P043RotationPhysicalCutoff.gOutgoing x d n S hn anchor w.B p.val
    change actualOriginalFrame S.bundle q
        (colour x d n S hS anchor hAb p
          (a • tangent x d S hS hAb anchor J C cv (c•s) p.val v'))=
      c•actualOriginalFrame S.bundle q
        (colour x d n S hS anchor hAb p
          (a • tangent x d S hS hAb anchor J C cv s p.val v'))
    have hT : tangent x d S hS hAb anchor J C cv (c•s) p.val v'=
        c•tangent x d S hS hAb anchor J C cv s p.val v' :=
      DFunLike.congr_fun
        (P043RotationNativeSourceLinearity.tangent_smul x d S hS hAb anchor J C cv c s p.val) v'
    have hW := (congrArg (fun z : V0=>a•z) hT).trans
      (smul_comm a c (tangent x d S hS hAb anchor J C cv s p.val v'))
    have hC := (congrArg (colour x d n S hS anchor hAb p) hW).trans
      (map_smul (colour x d n S hS anchor hAb p) c
        (a • tangent x d S hS hAb anchor J C cv s p.val v'))
    exact (congrArg (actualOriginalFrame S.bundle q) hC).trans
      (map_smul (actualOriginalFrame S.bundle q) c
        (colour x d n S hS anchor hAb p
          (a • tangent x d S hS hAb anchor J C cv s p.val v')))
  · change tensor x d n S hS hAb anchor hn w.B (c•s) q v=
      c•tensor x d n S hS hAb anchor hn w.B s q v
    have hcs : tensor x d n S hS hAb anchor hn w.B (c•s) q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hn w.B (c•s) q h) v
    have hs : tensor x d n S hS hAb anchor hn w.B s q v=0 :=
      DFunLike.congr_fun (tensor_outside x d n S hS hAb anchor hn w.B s q h) v
    have hzero := (congrArg (fun z : ASDAdjoint.Fiber S.bundle q=>c•z) hs).trans (smul_zero c)
    exact hcs.trans hzero.symm

end P043OutgoingInverseTensorLinearityScalarScope

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)
local notation "SC" => SignedCore x d S hS hAb anchor D26 J C cv base
local notation "inc" => signedInclusion x d S hS hAb anchor D26 J C cv base

def sourceCore (s : SC) : OriginalCore S 1 R1 :=
  core x d n S hS hAb pos anchor hn w D26 R1 (inc s)
    (signedInclusion_signed x d S hS hAb anchor D26 J C cv base s)

theorem sourceCore_physical (s : SC) :
    physicalTensor S R1 (sourceCore x d n S hS hAb pos anchor hn w D26 R1 s)=
      tensor x d n S hS hAb anchor hn w.B (inc s) :=
  core_physical x d n S hS hAb pos anchor hn w D26 R1 (inc s)
    (signedInclusion_signed x d S hS hAb anchor D26 J C cv base s)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 300000 in
def sourceLinear : SC→ₗ[ℝ]OriginalCore S 1 R1 where
  toFun := sourceCore x d n S hS hAb pos anchor hn w D26 R1
  map_add' s t := by
    apply KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R1
    have hLeft := sourceCore_physical x d n S hS hAb pos anchor hn w D26 R1 (s+t)
    have hInput := congrArg
      (fun q : OrderedCore x d S hS hAb anchor J C cv 1 =>
        tensor x d n S hS hAb anchor hn w.B q)
      ((signedInclusion x d S hS hAb anchor D26 J C cv base).map_add s t)
    have hTensor := tensor_add x d n S hS hAb anchor hn w (inc s) (inc t)
    have hRead := congrArg₂ (fun a b : CovariantTensor S.bundle 1 => a+b)
      (sourceCore_physical x d n S hS hAb pos anchor hn w D26 R1 s)
      (sourceCore_physical x d n S hS hAb pos anchor hn w D26 R1 t)
    have hPhysical := (physicalTensorLinear S R1).map_add
      (sourceCore x d n S hS hAb pos anchor hn w D26 R1 s)
      (sourceCore x d n S hS hAb pos anchor hn w D26 R1 t)
    exact hLeft.trans (hInput.trans (hTensor.trans (hRead.symm.trans hPhysical.symm)))
  map_smul' c s := by
    change sourceCore x d n S hS hAb pos anchor hn w D26 R1 (c•s)=
      c•sourceCore x d n S hS hAb pos anchor hn w D26 R1 s
    apply KnotHolonomy.P043RotationOriginalCoreExt.physicalTensor_injective S R1
    have hLeft := sourceCore_physical x d n S hS hAb pos anchor hn w D26 R1 (c•s)
    have hInput := congrArg
      (fun q : OrderedCore x d S hS hAb anchor J C cv 1 =>
        tensor x d n S hS hAb anchor hn w.B q)
      ((signedInclusion x d S hS hAb anchor D26 J C cv base).map_smul c s)
    have hTensor := tensor_smul x d n S hS hAb anchor hn w c (inc s)
    have hRead := congrArg (fun q : CovariantTensor S.bundle 1 => c•q)
      (sourceCore_physical x d n S hS hAb pos anchor hn w D26 R1 s)
    have hPhysical := (physicalTensorLinear S R1).map_smul c
      (sourceCore x d n S hS hAb pos anchor hn w D26 R1 s)
    exact hLeft.trans (hInput.trans (hTensor.trans (hRead.symm.trans hPhysical.symm)))

theorem sourceLinear_physical (s : SC) :
    physicalTensor S R1 (sourceLinear x d n S hS hAb pos anchor hn w D26 R1 s)=
      tensor x d n S hS hAb anchor hn w.B (inc s) :=
  sourceCore_physical x d n S hS hAb pos anchor hn w D26 R1 s

#print axioms sourceLinear
#print axioms sourceLinear_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseCore

end
end SourceAssemblyPart6


end P043SourceLocalInverseAssemblyPart1
