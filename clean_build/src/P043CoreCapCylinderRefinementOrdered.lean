import P043CoreCapCylinderAlternatingTransport
import P043RotationRefinementEnergy
import P039ActualCapHodge
import P037BandFieldBase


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

def upOrdered (q : ℕ) : (QC q) →ₗ[ℝ] (OC q) :=
  (P043RotationRestrictedCore.equivalence x d S hS hAb anchor I C covers base
    base_zero base_add dichotomy).symm.toLinearMap.comp
      ((P043RotationLocalCore.SignedCore x d S hS hAb anchor D26 I Cs base D (q:=q)).subtype.comp
        (P043RotationLocalCore.equivalence x d S hS hAb anchor D26 I Cs base D (q:=q)).symm.toLinearMap)

theorem upOrdered_read (q : ℕ) (s : QC q) (p : Index I C) (z : NativeE 4)
    (hz : z∈(Cs p).target) :
    (upOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D q s).val p.1 z=
      s.val p z :=
  P043RotationRefinementEnergy.oldCore_read x d S hS hAb anchor D26 I C covers base
    base_zero base_add dichotomy D s p z hz

theorem upOrdered_signed (q : ℕ) (s : QC q) :
    OrderedSigned x d S hS hAb anchor D26 I C covers base
      (upOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D q s) :=
  P043RotationRestrictedCore.lift_signed x d S hS hAb anchor D26 I C covers base
    base_zero base_add dichotomy
    (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 I Cs base D s).val
    (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 I Cs base D s).property

def downOrdered {q : ℕ} (s : OC q)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s) : QC q :=
  P043RotationLocalCore.toQuotient x d S hS hAb anchor D26 I Cs base D
    ⟨P043RotationRestrictedCore.restrict x d S hS hAb anchor I C covers base base_zero base_add dichotomy s,
      P043RotationRestrictedCore.restrict_signed x d S hS hAb anchor D26 I C covers base
        base_zero base_add dichotomy s hs⟩

theorem downOrdered_read {q : ℕ} (s : OC q)
    (hs : OrderedSigned x d S hS hAb anchor D26 I C covers base s)
    (p : Index I C) (z : NativeE 4) (hz : z∈(Cs p).target) :
    (downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s hs).val p z=s.val p.1 z :=
  P043RotationRestrictedCore.restrict_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy s p z hz

#print axioms upOrdered
#print axioms upOrdered_signed
#print axioms downOrdered
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinementTarget
