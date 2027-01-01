import P043CoreCapCylinderRefinementTarget

/-! The same accepted genuine-target descent with a source AddCommMonoid.
Only the source algebra interface is generalized. The actual atlas, signed
suppliers, metrics, Hodge target, downTarget and its scalar/SD2 readbacks
are the original accepted objects. No source group is synthesized here. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinementTargetMonoid
open P043CoreCapCylinderRefinementTarget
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

variable (g0 : NativeMetricData (ofDiffeomorphicCover I C covers))
  (g1 : NativeMetricData (P043LocalQuotientAtlas.atlas I
    (charts I C base base_zero base_add dichotomy) base D))
  (hmetric : ∀(p : Index I C) (z : NativeE 4),g1.tensor p z=g0.tensor p.1 z)
local notation "H0" => P039ActualCapHodge.nativeData x d S hS hAb anchor A0 g0 nativeBasis
local notation "H1" => P039ActualCapHodge.nativeData x d S hS hAb anchor A1 g1 nativeBasis
local notation "TC0" => ActualNativeCores.Target A0 V0 B0 Ra0 H0 (Ro0 0)
local notation "TC1" => ActualNativeCores.Target A1 V1 B1 Ra1 H1 (Ro1 0)

section MonoidSource
variable {Y : Type*} [sourceAdd : AddCommMonoid Y] [sourceModule : Module ℝ Y]
  (F : Y→ₗ[ℝ]ActualNativeCores.Target (ofDiffeomorphicCover I C covers)
    (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers))
    (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers))
    (nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)
    (P039ActualCapHodge.nativeData x d S hS hAb anchor (ofDiffeomorphicCover I C covers) g0 nativeBasis)
    (nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0))
  (hF0 : ∀y,OrderedSigned x d S hS hAb anchor D26 I C covers base (F y).1)
  (hF2 : ∀y,OrderedSigned x d S hS hAb anchor D26 I C covers base
    (NativeTargetJets.alternatingCoreToOrdered
      (nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)
      (nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2) (F y).2.val))


include hmetric hF0 hF2 in
def descendLinear : Y→ₗ[ℝ]TC1 where
  toFun y := P043CoreCapCylinderRefinementTarget.downTarget x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
    g0 g1 hmetric (F y) (hF0 y) (hF2 y)
  map_add' y z := by
    apply Prod.ext
    · apply NativeCompactCore.ext_on
      intro p a ha
      change (downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
        (F (y+z)).1 (hF0 (y+z))).val p a=
        (downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
          (F y).1 (hF0 y)).val p a+
        (downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
          (F z).1 (hF0 z)).val p a
      rw [downOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ _ p a ha,
        downOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ _ p a ha,
        downOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ _ p a ha]
      exact congrArg (fun t : TC0=>t.1.val p.1 a) (map_add F y z)
    · apply Subtype.ext
      apply NativeCompactCore.ext_on
      intro p a ha
      change (downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
        (F (y+z)).2.val (hF2 (y+z))).val p a=
        (downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
          (F y).2.val (hF2 y)).val p a+
        (downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
          (F z).2.val (hF2 z)).val p a
      rw [downTwo_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ _ p a ha,
        downTwo_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ _ p a ha,
        downTwo_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ _ p a ha]
      exact congrArg (fun t : TC0=>t.2.val.val p.1 a) (map_add F y z)
  map_smul' c y := by
    apply Prod.ext
    · apply NativeCompactCore.ext_on
      intro p a ha
      change (downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
        (F (c•y)).1 (hF0 (c•y))).val p a=
        c • (downOrdered x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
          (F y).1 (hF0 y)).val p a
      rw [downOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ _ p a ha,
        downOrdered_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D _ _ p a ha]
      exact congrArg (fun t : TC0=>t.1.val p.1 a) (F.map_smul c y)
    · apply Subtype.ext
      apply NativeCompactCore.ext_on
      intro p a ha
      change (downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
        (F (c•y)).2.val (hF2 (c•y))).val p a=
        c • (downTwo x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
          (F y).2.val (hF2 y)).val p a
      have hweighted := downTwo_read x d S hS hAb anchor D26 I C covers base
        base_zero base_add dichotomy D (F (c•y)).2.val (hF2 (c•y)) p a ha
      have hplain := downTwo_read x d S hS hAb anchor D26 I C covers base
        base_zero base_add dichotomy D (F y).2.val (hF2 y) p a ha
      have hlinear : (F (c•y)).2.val.val p.1 a=c • (F y).2.val.val p.1 a :=
        congrArg (fun t : TC0=>t.2.val.val p.1 a) (F.map_smul c y)
      exact hweighted.trans (hlinear.trans (congrArg
        (fun T : NativeAlternating (A0).dimension 2 (V0 p.1)=>
          (c • T : NativeAlternating (A0).dimension 2 (V0 p.1))) hplain.symm))


/- Literal function readback: no alternate target map or transport. -/
include hmetric hF0 hF2 in
theorem descendLinear_apply (y : Y) :
    descendLinear x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
      g0 g1 hmetric F hF0 hF2 y =
    P043CoreCapCylinderRefinementTarget.downTarget x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
      g0 g1 hmetric (F y) (hF0 y) (hF2 y) := rfl

#print axioms descendLinear
#print axioms descendLinear_apply
end MonoidSource

section GroupReadback
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
  (F : Y→ₗ[ℝ]ActualNativeCores.Target (ofDiffeomorphicCover I C covers)
    (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers))
    (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers))
    (nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)
    (P039ActualCapHodge.nativeData x d S hS hAb anchor (ofDiffeomorphicCover I C covers) g0 nativeBasis)
    (nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 0))
  (hF0 : ∀y,OrderedSigned x d S hS hAb anchor D26 I C covers base (F y).1)
  (hF2 : ∀y,OrderedSigned x d S hS hAb anchor D26 I C covers base
    (NativeTargetJets.alternatingCoreToOrdered
      (nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2)
      (nativeOrdered x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2) (F y).2.val))


/- On a source with the original group instance, the new helper is the
same linear map as the accepted group helper. The function is the same
existing downTarget; extensionality forgets only the proof fields. -/
include hmetric hF0 hF2 in
theorem descendLinear_eq_group :
    descendLinear x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
      g0 g1 hmetric F hF0 hF2 =
    P043CoreCapCylinderRefinementTarget.descendLinear x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
      g0 g1 hmetric F hF0 hF2 := by
  apply LinearMap.ext
  intro y
  rfl

#print axioms descendLinear_eq_group
end GroupReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinementTargetMonoid
