import P043CoreCapCylinderRefinementOrdered


/-! Genuine scalar/SD2 cores through the actual all-centre finite quotient.
The scalar and both alternating slots retain their literal original chart
values. This is a type and atlas transport, with the metric readback made
explicit by each actual physical channel. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinementTarget
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields
open P043RotationNativeCoordinates P043QuotientAtlasAllRefinement
open P043CoreCapCylinderAlternatingTransport
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (base : ZMod n→Diffeomorph I I M M ∞)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k=>base k p))
local notation "Cs" => charts I C base base_zero base_add dichotomy
variable {X : Type v} [TopologicalSpace X] [T2Space X]
  (D : P043LocalQuotientAtlas.CoverData I
    (charts I C base base_zero base_add dichotomy) base X)
local notation "A0" => ofDiffeomorphicCover I C covers
local notation "A1" => P043LocalQuotientAtlas.atlas I Cs base D
local notation "V0" => nativeFibres x d S hS hAb anchor A0
local notation "V1" => nativeFibres x d S hS hAb anchor A1
local notation "B0" => nativeCoefficients x d S hS hAb anchor A0
local notation "B1" => P043LocalQuotientCoefficients.adjoint x d S hS hAb anchor D26 I Cs base D
local notation "Ro0" => nativeOrdered x d S hS hAb anchor A0
local notation "Ro1" => P043LocalQuotientCoefficients.ordered x d S hS hAb anchor D26 I Cs base D
local notation "Ra0" => nativeAlternating x d S hS hAb anchor A0 2
local notation "Ra1" => P043LocalQuotientCoefficients.alternating x d S hS hAb anchor D26 I Cs base D 2
local notation "OC" q => OrderedCore x d S hS hAb anchor I C covers q
local notation "QC" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 I Cs base D q
local notation "AC0" => ActualNativeCores.TwoForm A0 V0 B0 Ra0
local notation "AC1" => ActualNativeCores.TwoForm A1 V1 B1 Ra1

def upTwo : AC1 →ₗ[ℝ] AC0 :=
  (alternatingLinear A0 V0 B0 (Ro0 2) Ra0).comp
    ((upOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D 2).comp
      (NativeTargetJets.alternatingCoreToOrdered Ra1 (Ro1 2)))

theorem upTwo_read (s : AC1) (p : Index I C) (z : NativeE 4) (hz : z∈(Cs p).target) :
    (upTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s).val p.1 z=s.val p z := by
  change P043AlternatingTwoProjection.project
    ((upOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D 2
      (NativeTargetJets.alternatingCoreToOrdered Ra1 (Ro1 2) s)).val p.1 z)=s.val p z
  rw [upOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D 2 _ p z hz]
  exact P043AlternatingTwoProjection.project_alternating (s.val p z)

theorem upTwo_inclusion (s : AC1) :
    NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2)
      (upTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s)=
    upOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D 2
      (NativeTargetJets.alternatingCoreToOrdered Ra1 (Ro1 2) s) := by
  apply NativeCompactCore.ext_on
  intro i z hz
  let p := P043RotationRestrictedCore.pointIndex I C i z hz
  have hp := P043RotationRestrictedCore.pointIndex_target I C base base_zero base_add dichotomy i z hz
  change ((upTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s).val p.1 z).toContinuousMultilinearMap=
    (upOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D 2
      (NativeTargetJets.alternatingCoreToOrdered Ra1 (Ro1 2) s)).val p.1 z
  rw [upTwo_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s p z hp,
    upOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D 2 _ p z hp]
  rfl

def downTwo (s : AC0)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base
      (NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2) s)) : AC1 :=
  alternatingLinear A1 V1 B1 (Ro1 2) Ra1
    (downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
      (NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2) s) hs)

theorem downTwo_read (s : AC0)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base
      (NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2) s))
    (p : Index I C) (z : NativeE 4) (hz : z∈(Cs p).target) :
    (downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs).val p z=s.val p.1 z := by
  change P043AlternatingTwoProjection.project
    ((downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
      (NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2) s) hs).val p z)=s.val p.1 z
  rw [downOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ hs p z hz]
  exact P043AlternatingTwoProjection.project_alternating (s.val p.1 z)

#print axioms upTwo
#print axioms upTwo_inclusion
#print axioms downTwo
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinementTarget
