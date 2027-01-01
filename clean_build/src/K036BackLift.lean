import P043RotationRestrictedSigned
import P043RotationLocalSignedCore
import P043RotationRefinementEnergy
import FastBound
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.K036BackLift
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates
open P043QuotientAtlasAllRefinement NativeFiniteJets P039FlatSignedSource
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (base : ZMod n→ Diffeomorph I I M M ∞)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k=>base k p))
local notation "Cs" => charts I C base base_zero base_add dichotomy
variable {X : Type v} [TopologicalSpace X] [T2Space X]
  (D : P043LocalQuotientAtlas.CoverData I (charts I C base base_zero base_add dichotomy) base X)
local notation "A0" => ofDiffeomorphicCover I C covers
local notation "A1" => P043LocalQuotientAtlas.atlas I Cs base D
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "QC" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 I Cs base D q

local notation "smallCover" => charts_cover I C base covers base_zero base_add dichotomy
theorem read_back (s : QC 1) :
    signedInclusion x d S hS hAb anchor D26 I C covers base
      (P043RotationRestrictedCore.liftSigned x d S hS hAb anchor D26 I C covers base
        base_zero base_add dichotomy (P043RotationLocalSignedCore.backward
          x d S hS hAb anchor D26 I Cs base D s)) =
    P043RotationRefinementEnergy.oldCore x d S hS hAb anchor D26 I C covers base
        base_zero base_add dichotomy D s := by
  let t := P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 I Cs base D s
  let b := P043RotationLocalSignedCore.backward x d S hS hAb anchor D26 I Cs base D s
  let L := fun z : OrderedCore x d S hS hAb anchor I Cs smallCover 1 =>
    P043RotationRestrictedCore.lift x d S hS hAb anchor I C covers base
      base_zero base_add dichotomy z
  let z := signedInclusion x d S hS hAb anchor D26 I Cs smallCover base b
  have hs := signedInclusion_signed x d S hS hAb anchor D26 I Cs smallCover base b
  have hp := P043RotationRestrictedCore.lift_signed x d S hS hAb anchor D26 I C covers base
    base_zero base_add dichotomy z hs
  have ha := P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 I C covers base (L z) hp
  have hb := P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 I Cs D.chart_cover
    base t.val t.property
  k036_done (ha.trans (congrArg L hb))

#print axioms read_back
end KnotHolonomy.ContractRevision20261117.SourceForward0306.K036BackLift
end
