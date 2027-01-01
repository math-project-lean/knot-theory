import K036OutgoingMixed
import ReverseMatched
import CylinderRanks
import CapSupport
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Back.Global
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P043CoreCapCylinderGlobalTarget Knot036.Atlas P043AlternatingTwoProjection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields
open P043RotationNativeCoordinates P043CoreCapCylinderAlternatingTransport
universe u v w r

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type v}
  (C0 : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (cal : P037OrientedGeometry.CalibrationData I C0)
  (covers0 : ∀p : M,∃i,p∈(C0 i).source)
  (g0 : NativeMetricData (ofDiffeomorphicCover I C0 covers0))
  (L : Diffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (hsign : ∀i (p : (C0 i).source),cal.sign i p=P037GlobalCalibration.sourceSign I C0 L i p)
local notation "C" => P037OrientedGeometry.charts I C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover I C0 cal covers0
variable (base : ZMod n→Diffeomorph I I M M ∞)
  {X : Type} [TopologicalSpace X] (D : P043RotationQuotientAtlas.LinearCover X 4 n)
  (hconj : ∀k z,L.symm (D.deck k z)=base k (L.symm z))
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "Bq" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "Roq" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D
local notation "QC" q => P043RotationQuotientAtlas.OrderedCore D V Bq (Roq q)
local notation "OC" q => OrderedCore x d S hS hAb anchor I C cv q
local notation "R" => localToGlobal I C L

variable (gq : NativeMetricData (P043RotationQuotientAtlas.atlas D))
  (hmetric : ∀z v w,gq.tensor () z v w=P043PartialMetricRechart.tensor I C0 covers0 g0 L.toPartialDiffeomorph z v w)


local notation "os" => OrderedSigned x d S hS hAb anchor D26 I C cv base
local notation "readQ" => ordered x d S hS hAb anchor D26 I C0 cal covers0 L D
local notation "glob" => globalField x d S hS hAb anchor I C cv
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1700000

include hconj in
def descend {q : ℕ} (s : OC q) (hs : (os) s) : QC q :=
  P043RotationQuotientAtlas.ofField D V Bq (Roq q)
    ((glob) s L)
    (globalField_smooth x d S hS hAb anchor I C cv s L)
    (globalField_support x d S hS hAb anchor I C cv s L).choose
    (globalField_support x d S hS hAb anchor I C cv s L).choose_spec.1
    (globalField_support x d S hS hAb anchor I C cv s L).choose_spec.2
    (globalField_signed x d S hS hAb anchor D26 I C cv base s hs L D.deck hconj)
    (fun _ _ => rfl)
local notation "DN" => descend x d S hS hAb anchor D26 I C0 cal covers0 L base D hconj

theorem field_read {q : ℕ} (s : QC q) (z : NativeE 4) :
    (glob) (runLinear ((readQ) q) s) L z = s.val () z := by
  exact globalField_pullCore x d S hS hAb anchor I C cv L (s.val ())
    (P043RotationQuotientAtlas.core_smooth D V Bq (Roq q) s)
    (P043RotationQuotientAtlas.core_support D V Bq (Roq q) s).choose
    (P043RotationQuotientAtlas.core_support D V Bq (Roq q) s).choose_spec.1
    (P043RotationQuotientAtlas.core_support D V Bq (Roq q) s).choose_spec.2 z

theorem lift_descend {q : ℕ} (s : OC q) (hs : (os) s) :
    runLinear ((readQ) q) ((DN) s hs) = s := by
  apply globalField_injective x d S hS hAb anchor I C cv L
  funext z
  exact field_read x d S hS hAb anchor D26 I C0 cal covers0 L D ((DN) s hs) z

theorem ordered_injective (q : ℕ) :
    Function.Injective (runLinear ((readQ) q)) := by
  intro s t h
  apply NativeCompactCore.ext
  intro i z
  cases i
  have hh := congrArg (fun a : OC q => (glob) a L z) h
  exact (field_read x d S hS hAb anchor D26 I C0 cal covers0 L D s z).symm.trans
    (hh.trans (field_read x d S hS hAb anchor D26 I C0 cal covers0 L D t z))

theorem read_at {q : ℕ} (s : OC q) (hs : (os) s) (i : ι × Bool)
    (z : NativeE 4) (hz : z ∈ (C i).target) (v : Fin q → NativeE 4) :
    ((DN) s hs).val () (R i z) v =
      s.val i z (fun j => (P043CoreCapCylinderGlobalPositive.tangent I C0 cal L i z hz).symm (v j)) := by
  let T := P043CoreCapCylinderGlobalPositive.tangent I C0 cal L i z hz
  have hT (a : NativeE 4) : fderiv ℝ (R i) z (T.symm a) = a := by
    rw [← P043CoreCapCylinderGlobalPositive.tangent_read I C0 cal L i z hz]
    exact T.apply_symm_apply a
  have h := ordered_read x d S hS hAb anchor D26 I C0 cal covers0 L D q ((DN) s hs)
    i z hz (fun j => T.symm (v j))
  change (runLinear ((readQ) q) ((DN) s hs)).val i z _ = _ at h
  rw [lift_descend] at h
  simp only [hT] at h
  exact h.symm

#print axioms descend
#print axioms field_read
#print axioms lift_descend
#print axioms ordered_injective
#print axioms read_at
end Knot036.Back.Global
end