import P043CoreCapCylinderGlobalPositive
import P039ActualCapHodge
import P043CoreCapCylinderAlternatingTransport
import P043CoreCapCylinderPositiveHodge
import P043RotationGlobalSignedCore

/-! Lift the actual one-chart global finite quotient target to the full
positive native cover. Every ordered slot is the genuine global coordinate
pullback; the original positive metric supplies self-duality on all charts. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderGlobalTarget
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields
open P043RotationNativeCoordinates P043CoreCapCylinderAlternatingTransport
universe u v w r

/-! The original unit-scalar Hodge pullback and equality transport,
checked once on a generic coefficient space. -/
private theorem unit_selfDual_pullback {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (g h : NativeE 4→L[ℝ]NativeE 4→L[ℝ]ℝ)
    (T : NativeE 4≃L[ℝ]NativeE 4) (hT : 0<T.toLinearMap.det)
    (hmetric : ∀v w,h (T v) (T w)=g v w)
    (A : NativeAlternating 4 2 W)
    (hA : calibratedHodge nativeBasis h 1 A=A) :
    calibratedHodge nativeBasis g 1 (A.compContinuousLinearMap T.toContinuousLinearMap)=
      A.compContinuousLinearMap T.toContinuousLinearMap := by
  simpa only [one_smul] using
    (P043CoreCapCylinderPositiveHodge.isometry_selfDual g h T hT hmetric A hA 1)

private theorem selfDual_of_value_eq {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (g : NativeE 4→L[ℝ]NativeE 4→L[ℝ]ℝ)
    (A B : NativeAlternating 4 2 W) (hAB : A=B)
    (hB : calibratedHodge nativeBasis g 1 B=B) :
    calibratedHodge nativeBasis g 1 A=A :=
  (congrArg (fun Q : NativeAlternating 4 2 W=>calibratedHodge nativeBasis g 1 Q) hAB).trans
    (hB.trans hAB.symm)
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
local notation "g" => P037OrientedGeometry.metric I C0 cal covers0 g0
local notation "A" => ofDiffeomorphicCover I C cv
variable (base : ZMod n→Diffeomorph I I M M ∞)
  {X : Type} [TopologicalSpace X] (D : P043RotationQuotientAtlas.LinearCover X 4 n)
  (hconj : ∀k z,L.symm (D.deck k z)=base k (L.symm z))
local notation "Aq" => P043RotationQuotientAtlas.atlas D
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "V0" => nativeFibres x d S hS hAb anchor A
local notation "Vq" => nativeFibres x d S hS hAb anchor Aq
local notation "B0" => nativeCoefficients x d S hS hAb anchor A
local notation "Bq" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "Ro0" => nativeOrdered x d S hS hAb anchor A
local notation "Roq" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D
local notation "Ra0" => nativeAlternating x d S hS hAb anchor A 2
local notation "Raq" => P043QuotientCoefficients.alternating x d S hS hAb anchor D26 D 2
local notation "QC" q => P043RotationQuotientAtlas.OrderedCore D V Bq (Roq q)
local notation "OC" q => OrderedCore x d S hS hAb anchor I C cv q
local notation "AC" => ActualNativeCores.TwoForm A V0 B0 Ra0
local notation "ACq" => ActualNativeCores.TwoForm Aq Vq Bq Raq
local notation "R" => localToGlobal I C L


def ordered (q : ℕ) : (QC q)→ₗ[ℝ](OC q) where
  toFun s := pullCore x d S hS hAb anchor I C cv L (s.val ())
    (P043RotationQuotientAtlas.core_smooth D V Bq (Roq q) s)
    (P043RotationQuotientAtlas.core_support D V Bq (Roq q) s).choose
    (P043RotationQuotientAtlas.core_support D V Bq (Roq q) s).choose_spec.1
    (P043RotationQuotientAtlas.core_support D V Bq (Roq q) s).choose_spec.2
  map_add' s t := by
    apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousMultilinearMap.ext
    intro v
    change pullFamily x d S hS hAb anchor I C L ((s+t).val ()) i z v=
      pullFamily x d S hS hAb anchor I C L (s.val ()) i z v+
      pullFamily x d S hS hAb anchor I C L (t.val ()) i z v
    rw [pullFamily_read x d S hS hAb anchor I C L _ i z hz,
      pullFamily_read x d S hS hAb anchor I C L _ i z hz,
      pullFamily_read x d S hS hAb anchor I C L _ i z hz]
    rfl
  map_smul' c s := by
    apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousMultilinearMap.ext
    intro v
    change pullFamily x d S hS hAb anchor I C L ((c•s).val ()) i z v=
      c • pullFamily x d S hS hAb anchor I C L (s.val ()) i z v
    rw [pullFamily_read x d S hS hAb anchor I C L _ i z hz,
      pullFamily_read x d S hS hAb anchor I C L _ i z hz]
    rfl

theorem ordered_read (q : ℕ) (s : QC q) (i : ι×Bool) (z : NativeE 4) (hz : z∈(C i).target)
    (v : Fin q→NativeE 4) :
    (ordered x d S hS hAb anchor D26 I C0 cal covers0 L D q s).val i z v=
      s.val () (R i z) (fun j=>fderiv ℝ (R i) z (v j)) :=
  pullFamily_read x d S hS hAb anchor I C L _ i z hz v

include hconj in
theorem ordered_signed (q : ℕ) (s : QC q) :
    OrderedSigned x d S hS hAb anchor D26 I C cv base
      (ordered x d S hS hAb anchor D26 I C0 cal covers0 L D q s) :=
  pullCore_signed x d S hS hAb anchor D26 I C cv base L D.deck hconj
    (s.val ()) (P043RotationQuotientAtlas.core_smooth D V Bq (Roq q) s)
    (P043RotationQuotientAtlas.core_support D V Bq (Roq q) s).choose
    (P043RotationQuotientAtlas.core_support D V Bq (Roq q) s).choose_spec.1
    (P043RotationQuotientAtlas.core_support D V Bq (Roq q) s).choose_spec.2
    (P043RotationQuotientAtlas.core_signed D V Bq (Roq q) s)


def two : ACq→ₗ[ℝ]AC :=
  (alternatingLinear A V0 B0 (Ro0 2) Ra0).comp
    ((ordered x d S hS hAb anchor D26 I C0 cal covers0 L D 2).comp
      (NativeTargetJets.alternatingCoreToOrdered Raq (Roq 2)))

theorem two_read (s : ACq) (i : ι×Bool) (z : NativeE 4) (hz : z∈(C i).target) :
    (two x d S hS hAb anchor D26 I C0 cal covers0 L D s).val i z=
      (s.val () (R i z)).compContinuousLinearMap (fderiv ℝ (R i) z) := by
  change P043AlternatingTwoProjection.project
    (pullFamily x d S hS hAb anchor I C L
      (fun y=>(s.val () y).toContinuousMultilinearMap) i z)=_
  rw [pullFamily,if_pos hz]
  exact P043AlternatingTwoProjection.project_alternating
    ((s.val () (R i z)).compContinuousLinearMap (fderiv ℝ (R i) z))

theorem two_inclusion (s : ACq) :
    NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2)
      (two x d S hS hAb anchor D26 I C0 cal covers0 L D s)=
    ordered x d S hS hAb anchor D26 I C0 cal covers0 L D 2
      (NativeTargetJets.alternatingCoreToOrdered Raq (Roq 2) s) := by
  apply NativeCompactCore.ext_on
  intro i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  change (two x d S hS hAb anchor D26 I C0 cal covers0 L D s).val i z v=_
  have htwo := congrArg (fun Q : NativeAlternating 4 2 V=>Q v)
    (two_read x d S hS hAb anchor D26 I C0 cal covers0 L D s i z hz)
  have hordered := ordered_read x d S hS hAb anchor D26 I C0 cal covers0 L D 2
    (NativeTargetJets.alternatingCoreToOrdered Raq (Roq 2) s) i z hz v
  exact htwo.trans hordered.symm

variable (gq : NativeMetricData (P043RotationQuotientAtlas.atlas D))
  (hmetric : ∀z v w,gq.tensor () z v w=P043PartialMetricRechart.tensor I C0 covers0 g0 L.toPartialDiffeomorph z v w)
local notation "H0" => P039ActualCapHodge.nativeData x d S hS hAb anchor A g nativeBasis
local notation "Hq" => P039ActualCapHodge.nativeData x d S hS hAb anchor Aq gq nativeBasis
local notation "TC" => ActualNativeCores.Target A V0 B0 Ra0 H0 (Ro0 0)
local notation "TCq" => ActualNativeCores.Target Aq Vq Bq Raq Hq (Roq 0)


include hsign hmetric in
def target : TCq→ₗ[ℝ]TC where
  toFun s := ⟨ordered x d S hS hAb anchor D26 I C0 cal covers0 L D 0 s.1,
    ⟨two x d S hS hAb anchor D26 I C0 cal covers0 L D s.2.val,by
      intro i z hz
      have hA := s.2.property () (R i z) (mem_univ _)
      rw [P039ActualCapHodge.nativeData_actual] at hA ⊢
      let T := P043CoreCapCylinderGlobalPositive.tangent I C0 cal L i z hz
      have hm : ∀v w,gq.tensor () (R i z) (T v) (T w)=(g).tensor i z v w := by
        intro v w
        rw [hmetric]
        exact P043CoreCapCylinderGlobalPositive.metric I C0 cal covers0 g0 L i z hz v w
      have hh := unit_selfDual_pullback
        ((g).tensor i z) (gq.tensor () (R i z)) T
        (P043CoreCapCylinderGlobalPositive.tangent_positive I C0 cal L hsign i z hz)
        hm (s.2.val.val () (R i z)) hA
      have hslot := congrArg
        (fun Q : NativeE 4→L[ℝ]NativeE 4=>
          (s.2.val.val () (R i z)).compContinuousLinearMap Q)
        (P043CoreCapCylinderGlobalPositive.tangent_read I C0 cal L i z hz).symm
      have hvalue := (two_read x d S hS hAb anchor D26 I C0 cal covers0 L D
        s.2.val i z hz).trans hslot
      change calibratedHodge nativeBasis ((g).tensor i z) 1
        ((two x d S hS hAb anchor D26 I C0 cal covers0 L D s.2.val).val i z)=_
      exact selfDual_of_value_eq ((g).tensor i z) _ _ hvalue hh⟩⟩
  map_add' s t := by
    apply Prod.ext
    · exact map_add _ s.1 t.1
    · apply Subtype.ext
      exact map_add _ s.2.val t.2.val
  map_smul' c s := by
    apply Prod.ext
    · exact LinearMap.map_smul
        (ordered x d S hS hAb anchor D26 I C0 cal covers0 L D 0) c s.1
    · apply Subtype.ext
      exact LinearMap.map_smul
        (two x d S hS hAb anchor D26 I C0 cal covers0 L D) c s.2.val

#print axioms target
#print axioms ordered_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderGlobalTarget
