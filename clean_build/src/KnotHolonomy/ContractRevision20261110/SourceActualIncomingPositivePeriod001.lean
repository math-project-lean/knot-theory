import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryPeriod001
import KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingPositiveTransport001

/-!
The retained incoming real period is exactly -2*pi*omega under the
ORIGINAL PositiveNormalConvention. The previously reviewed positive
normal-period limit and actual frozen-circle transport are reused; the
old tube transport sign disjunction is resolved by the actual incoming
ambient/surface orientation proof. No first-line swap or replacement cap
character is selected. This refinement leaves the already proved full
SU2 n-multiple cancellation untouched.
DRAFT_UNCOMPILED: incoming positive transport and same-source audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators unitInterval

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingPositivePeriod001
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development SphereIntegration SingularAnalysis ReferenceConnection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts ASDAdjoint
open ASDGeometry ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeNormalComplementChart
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ContractRevision20261031
open ActualOriginalEndPuncturedChart ActualOriginalTubeMeridianTransport
open FixedPuncturedProductWinding NativeNormalMeridianCoordinates
open ActualNormalMeridianRegularBound ActualNormalMeridianScalarLimit ActualNormalMeridianExactPeriod
open ActualAbelianCylinderPeriod FixedClosedCylinderPeriod
open ActualBoundaryMeridianPhaseTransport NativeActualMeridianCurve
open NativeActualMeridianCircle NativeActualMeridianFrozenTransport
open KnotHolonomy.ContractRevision20261109
open SourceUnknotRetraction SourceUnknotMeridianGenerator
open SourceOriginalIncomingPositiveTransport001 SourceActualIncomingBoundaryPeriod001
open SourceOriginalPositiveMeridianPeriod
open SourceActualBoundaryScalarPeriod SourceActualBoundaryScalarPeriodReadback
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (anchor : Circle)

include hS anchor in
theorem exists_actualIncomingSmallTube_scalarPeriod
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (hPositive : PositiveNormalConvention S) (hAb : AbelianBoundary S) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : TubeRadial unknotRepresentative, (r : ℝ) < R →
      actualBoundaryScalarMeridianPeriod S false 0 r = -((2 * Real.pi) * omega) := by
  let G := S.completion
  let zTube : Model 2 := WithLp.toLp 2 ![0,2]
  have hzTube : 0<zTube 1 := by norm_num [zTube]
  let p := originalEndSurfaceAtTwo (d:=disk) false 1
  let C := S.metricData.normalCharts p
  let b := baseCoordinates (C.chart.symm (Completion.surfaceMap disk p))
  have hpoint : surfaceEndPoint (d:=disk) false zTube=p := by
    simp [surfaceEndPoint,zTube,p,originalEndSurfaceAtTwo]
  have hzero : originalEndTube (d:=disk) false zTube 0=Completion.surfaceMap disk p := by
    simp [originalEndTube,zTube,p,originalEndSurfaceAtTwo,
      tubeMap_zero,Completion.surfaceMap_innerEnd,Completion.surfaceMap_outerEnd]
  have hT := exists_actualOriginalIncomingTube_positive_transport S hS hPositive zTube hzTube
  dsimp only at hT
  rw [hpoint,hzero] at hT
  obtain ⟨Rb,hRb,hbox,delta,hdelta,htransport⟩ := hT
  obtain ⟨Rn,hRn,fcyl,hfcyl,hliteral,hclosed,hread,hperiod⟩ :=
    exists_originalPositiveMeridian_exact_scalar_period S hS hR hAb false 1
  let rnormal := min Rb Rn/2
  have hrnormal : 0<rnormal := half_pos (lt_min hRb hRn)
  have hrb : rnormal<Rb := (half_lt_self (lt_min hRb hRn)).trans_le (min_le_left _ _)
  have hrn : rnormal<Rn := (half_lt_self (lt_min hRb hRn)).trans_le (min_le_right _ _)
  let post := actualEndProductChart G C false b Rb hbox
  let sec := puncturedProductSection b Rb rnormal hrnormal hrb
  let N := post.comp sec
  obtain ⟨q0,endAnchor,hfcyl_def⟩ := hliteral
  have hNread (t : ℝ) : N (Circle.exp t)=fcyl (rnormal,t) := by
    let w := nativeMeridianCoordinates b rnormal t
    have hn : ¬ (w 2=0 ∧ w 3=0) := (nativeMeridianCoordinates_geometry b hrnormal t).2.2.1
    have hcoords : normalBaseComplexSplit.symm (sec (Circle.exp t)).val=w :=
      normalBaseComplexSplit_nativeMeridian b rnormal t
    have hnorm : ‖rnormal • (Circle.exp t : ℂ)‖<Rb := by
      simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hrnormal,Circle.norm_coe,mul_one] using hrb
    have hsrc0 := (hbox b (rnormal • (Circle.exp t : ℂ)) (by simpa [b,C] using hRb) hnorm).1
    have hsrc : w∈C.chart.source := by
      change normalBaseComplexSplit.symm (sec (Circle.exp t)).val∈C.chart.source at hsrc0
      rw [hcoords] at hsrc0
      exact hsrc0
    let q := actualNormalComplementChart G C q0 w
    have hq : q.val=C.chart (normalBaseComplexSplit.symm (sec (Circle.exp t)).val) :=
      (actualNormalComplementChart_val G C q0 w
        ((mem_actualNormalComplementChart_source G C q0 w).mpr ⟨hsrc,hn⟩)).trans
          (congrArg C.chart hcoords.symm)
    have hp := actualEndProductChart_readback G C false b Rb hbox (sec (Circle.exp t)) q hq endAnchor
    calc
      N (Circle.exp t)=endBoundary G false endAnchor q := hp
      _ = fcyl (rnormal,t) := by rw [hfcyl_def]
  have hNcurve : (fun t : ℝ => N (Circle.exp t))=(fun t : ℝ => fcyl (rnormal,t)) := funext hNread
  have hgam : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (fun t : ℝ => N (Circle.exp t)) := by
    rw [hNcurve]
    intro t
    exact (hfcyl.contMDiffAt ((cylinderStrip_isOpen Rn).mem_nhds
      (show (rnormal,t)∈cylinderStrip Rn from ⟨hrnormal,hrn⟩))).comp t
        (show ContDiff ℝ ∞ (fun s : ℝ => (rnormal,s)) from
          contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hNperiod := actualBoundaryCircle_scalarPeriodHom S hS anchor false hAb N hgam
  rw [hNcurve, hperiod rnormal hrnormal hrn] at hNperiod
  let gN := FundamentalGroup.map N 1 positiveClass
  refine ⟨delta, hdelta, ?_⟩
  intro r hrdelta
  obtain ⟨f, hf, hfBoundary, hclass⟩ := htransport (r : ℝ) r.property.1 hrdelta
  let mu := post.comp f
  let gmu := FundamentalGroup.map mu 1 positiveClass
  obtain ⟨path, hpath⟩ := hclass rnormal hrnormal hrb
  have hbase := actualBoundaryScalarPeriodHom_basepoint S hS anchor false hAb path gmu
  have hmuperiod : Multiplicative.toAdd
      (actualBoundaryScalarPeriodHom S hS anchor false hAb (mu 1) gmu) =
        -((2 * Real.pi) * omega) := by
    have he : actualBoundaryScalarPeriodHom S hS anchor false hAb (mu 1) gmu =
        actualBoundaryScalarPeriodHom S hS anchor false hAb (N 1) gN :=
      hbase.symm.trans (congrArg
        (actualBoundaryScalarPeriodHom S hS anchor false hAb (N 1)) hpath)
    exact (congrArg Multiplicative.toAdd he).trans hNperiod
  have hmucurve (t : ℝ) : mu (Circle.exp t) = nativeActualMeridianCurve (endKnot (K := K) false) 0 r t := by
    apply Subtype.ext
    change (post (f (Circle.exp t))).val =
      tubeMap (endKnot (K := K) false)
        (AddCircle.homeomorphCircle' (0 : TubeAngle), (r : ℝ) • circleCoordinates (Circle.exp t))
    rw [hfBoundary]
    simp [zTube, AddCircle.homeomorphCircle'_apply_mk]
  have hmuC : (fun t : ℝ => mu (Circle.exp t)) = nativeActualMeridianCurve (endKnot (K := K) false) 0 r :=
    funext hmucurve
  have hmuSmooth : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (fun t : ℝ => mu (Circle.exp t)) := by
    rw [hmuC]
    exact nativeActualMeridianCurve_contMDiff (endKnot (K := K) false) 0 r
  have hreadMu := actualBoundaryCircle_scalarPeriodHom S hS anchor false hAb mu hmuSmooth
  have hvalue : actualBoundaryCurveScalarPeriod S false (fun t : ℝ => mu (Circle.exp t)) =
      -((2 * Real.pi) * omega) := hreadMu.symm.trans hmuperiod
  rw [hmuC] at hvalue
  exact hvalue

/-- Exact real period from the actual positive incoming normal transport. -/
theorem actualIncomingFrozenScalarPeriod_positive
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (hPositive : PositiveNormalConvention S) (hAb : AbelianBoundary S) :
    actualIncomingFrozenScalarPeriod S hS anchor hAb = -((2 * Real.pi) * omega) := by
  obtain ⟨R,hRpos,hperiod⟩ := exists_actualIncomingSmallTube_scalarPeriod
    S hS anchor hR hPositive hAb
  let radius := min R (tubeRadius unknotRepresentative)/2
  have hmin : 0 < min R (tubeRadius unknotRepresentative) :=
    lt_min hRpos (tubeRadius_pos unknotRepresentative)
  let r : TubeRadial unknotRepresentative :=
    ⟨radius,half_pos hmin,(half_lt_self hmin).trans_le (min_le_right _ _)⟩
  have hr : (r : ℝ) < R := (half_lt_self hmin).trans_le (min_le_left _ _)
  let N := nativeActualMeridianCircle unknotRepresentative
    (AddCircle.homeomorphCircle' (0 : TubeAngle)) r
  have hNcurve : (fun t : ℝ => N (Circle.exp t)) =
      nativeActualMeridianCurve unknotRepresentative 0 r := rfl
  have hNsmooth : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (fun t : ℝ => N (Circle.exp t)) := by
    rw [hNcurve]
    exact nativeActualMeridianCurve_contMDiff unknotRepresentative 0 r
  have hNread := actualBoundaryCircle_scalarPeriodHom S hS anchor false hAb N hNsmooth
  have hNvalue : Multiplicative.toAdd
      (actualBoundaryScalarPeriodHom S hS anchor false hAb (N 1)
        (FundamentalGroup.map N 1 positiveClass)) = -((2 * Real.pi) * omega) := by
    have he := hNread.trans (congrArg (actualBoundaryCurveScalarPeriod S false) hNcurve)
    exact he.trans (hperiod r hr)
  let M := nativeActualMeridianCircle unknotRepresentative 1 r
  let gM := FundamentalGroup.map M 1 positiveClass
  obtain ⟨q,hq⟩ := exists_nativeActualMeridianCircle_zeroTransport unknotRepresentative 1 r
  have hMbase := actualBoundaryScalarPeriodHom_basepoint S hS anchor false hAb q gM
  have hMN : actualBoundaryScalarPeriodHom S hS anchor false hAb (M 1) gM =
      actualBoundaryScalarPeriodHom S hS anchor false hAb (N 1)
        (FundamentalGroup.map N 1 positiveClass) :=
    hMbase.symm.trans (congrArg
      (actualBoundaryScalarPeriodHom S hS anchor false hAb (N 1)) hq)
  let p := (nativeActualMeridianCircle_frozenHomotopy unknotRepresentative r).evalAt 1
  have hF := actualBoundaryScalarPeriodHom_basepoint S hS anchor false hAb p gM
  rw [nativeActualMeridianCircle_frozenTransport] at hF
  have he : actualIncomingFrozenScalarPeriod S hS anchor hAb =
      Multiplicative.toAdd
      (actualBoundaryScalarPeriodHom S hS anchor false hAb (N 1)
        (FundamentalGroup.map N 1 positiveClass)) :=
    congrArg Multiplicative.toAdd (hF.trans hMN)
  exact he.trans hNvalue

#print axioms exists_actualIncomingSmallTube_scalarPeriod
#print axioms actualIncomingFrozenScalarPeriod_positive
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingPositivePeriod001
