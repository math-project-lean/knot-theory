import KnotHolonomy.ContractRevision20261110.SourceOriginalPositiveMeridianPeriod
import KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarPeriodReadback
import KnotHolonomy.ContractRevision20261109.SourceUnknotMeridianGenerator
import KnotHolonomy.ContractRevision20261031.ActualOriginalTubeMeridianTransport

/-!
The literal incoming unknot boundary, original first-line reduction and
original real scalar period. The actual chart-to-tube homotopy supplies
its orientation internally. No Weyl change or freely chosen sign is used.
The resulting FULL SU(2) nu-fold identity is derived from the retained
original chart's integrality, including central values. This file does
not identify a punctured gauge with a full-axis cap gauge by arithmetic.
DRAFT_UNCOMPILED: parent runs the same-source kernel and owned-axiom audit.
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

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryPeriod001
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
open SourceOriginalPositiveMeridianPeriod
open SourceActualBoundaryScalarPeriod SourceActualBoundaryScalarPeriodReadback
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (anchor : Circle)

include hS anchor in
theorem exists_actualSmallTube_scalarPeriod_sign
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (hAb : AbelianBoundary S) (side : Bool) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : TubeRadial (endKnot (K := K) side), (r : ℝ) < R →
      actualBoundaryScalarMeridianPeriod S side 0 r = -((2 * Real.pi) * omega) ∨
      actualBoundaryScalarMeridianPeriod S side 0 r = ((2 * Real.pi) * omega) := by
  let G := S.completion
  let zTube : Model 2 := WithLp.toLp 2 ![0,2]
  have hzTube : 0<zTube 1 := by norm_num [zTube]
  let p := originalEndSurfaceAtTwo (d:=disk) side 1
  let C := S.metricData.normalCharts p
  let b := baseCoordinates (C.chart.symm (Completion.surfaceMap disk p))
  have hpoint : surfaceEndPoint (d:=disk) side zTube=p := by
    cases side <;> simp [surfaceEndPoint,zTube,p,originalEndSurfaceAtTwo]
  have hzero : originalEndTube (d:=disk) side zTube 0=Completion.surfaceMap disk p := by
    cases side <;> simp [originalEndTube,zTube,p,originalEndSurfaceAtTwo,
      tubeMap_zero,Completion.surfaceMap_innerEnd,Completion.surfaceMap_outerEnd]
  have hT := exists_actualOriginalTube_normalMeridian_transport S hS side zTube hzTube
  dsimp only at hT
  rw [hpoint,hzero] at hT
  obtain ⟨Rb,hRb,hbox,delta,hdelta,htransport⟩ := hT
  obtain ⟨Rn,hRn,fcyl,hfcyl,hliteral,hclosed,hread,hperiod⟩ :=
    exists_originalPositiveMeridian_exact_scalar_period S hS hR hAb side 1
  let rnormal := min Rb Rn/2
  have hrnormal : 0<rnormal := half_pos (lt_min hRb hRn)
  have hrb : rnormal<Rb := (half_lt_self (lt_min hRb hRn)).trans_le (min_le_left _ _)
  have hrn : rnormal<Rn := (half_lt_self (lt_min hRb hRn)).trans_le (min_le_right _ _)
  let post := actualEndProductChart G C side b Rb hbox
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
    have hp := actualEndProductChart_readback G C side b Rb hbox (sec (Circle.exp t)) q hq endAnchor
    calc
      N (Circle.exp t)=endBoundary G side endAnchor q := hp
      _ = fcyl (rnormal,t) := by rw [hfcyl_def]
  have hNcurve : (fun t : ℝ => N (Circle.exp t))=(fun t : ℝ => fcyl (rnormal,t)) := funext hNread
  have hgam : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (fun t : ℝ => N (Circle.exp t)) := by
    rw [hNcurve]
    intro t
    exact (hfcyl.contMDiffAt ((cylinderStrip_isOpen Rn).mem_nhds
      (show (rnormal,t)∈cylinderStrip Rn from ⟨hrnormal,hrn⟩))).comp t
        (show ContDiff ℝ ∞ (fun s : ℝ => (rnormal,s)) from
          contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hNperiod := actualBoundaryCircle_scalarPeriodHom S hS anchor side hAb N hgam
  rw [hNcurve, hperiod rnormal hrnormal hrn] at hNperiod
  let gN := FundamentalGroup.map N 1 positiveClass
  refine ⟨delta, hdelta, ?_⟩
  intro r hrdelta
  obtain ⟨f, hf, hfBoundary, hclass⟩ := htransport (r : ℝ) r.property.1 hrdelta
  let mu := post.comp f
  let gmu := FundamentalGroup.map mu 1 positiveClass
  obtain ⟨path, hpath⟩ := hclass rnormal hrnormal hrb
  have hbase := actualBoundaryScalarPeriodHom_basepoint S hS anchor side hAb path gmu
  have hmuperiod : Multiplicative.toAdd
      (actualBoundaryScalarPeriodHom S hS anchor side hAb (mu 1) gmu) =
        -((2 * Real.pi) * omega) ∨
      Multiplicative.toAdd
      (actualBoundaryScalarPeriodHom S hS anchor side hAb (mu 1) gmu) =
        ((2 * Real.pi) * omega) := by
    rcases hpath with hp | hp
    · have he : actualBoundaryScalarPeriodHom S hS anchor side hAb (mu 1) gmu =
          actualBoundaryScalarPeriodHom S hS anchor side hAb (N 1) gN :=
        hbase.symm.trans (congrArg
          (actualBoundaryScalarPeriodHom S hS anchor side hAb (N 1)) hp)
      exact Or.inl ((congrArg Multiplicative.toAdd he).trans hNperiod)
    · have he : actualBoundaryScalarPeriodHom S hS anchor side hAb (mu 1) gmu =
          (actualBoundaryScalarPeriodHom S hS anchor side hAb (N 1) gN)⁻¹ := by
        exact (hbase.symm.trans (congrArg
          (actualBoundaryScalarPeriodHom S hS anchor side hAb (N 1)) hp)).trans
            (map_inv _ _)
      apply Or.inr
      have hv := congrArg Multiplicative.toAdd he
      change Multiplicative.toAdd
        (actualBoundaryScalarPeriodHom S hS anchor side hAb (mu 1) gmu) =
          -Multiplicative.toAdd
            (actualBoundaryScalarPeriodHom S hS anchor side hAb (N 1) gN) at hv
      rw [hNperiod,neg_neg] at hv
      exact hv
  have hmucurve (t : ℝ) : mu (Circle.exp t) = nativeActualMeridianCurve (endKnot (K := K) side) 0 r t := by
    apply Subtype.ext
    change (post (f (Circle.exp t))).val =
      tubeMap (endKnot (K := K) side)
        (AddCircle.homeomorphCircle' (0 : TubeAngle), (r : ℝ) • circleCoordinates (Circle.exp t))
    rw [hfBoundary]
    simp [zTube, AddCircle.homeomorphCircle'_apply_mk]
  have hmuC : (fun t : ℝ => mu (Circle.exp t)) = nativeActualMeridianCurve (endKnot (K := K) side) 0 r :=
    funext hmucurve
  have hmuSmooth : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ (fun t : ℝ => mu (Circle.exp t)) := by
    rw [hmuC]
    exact nativeActualMeridianCurve_contMDiff (endKnot (K := K) side) 0 r
  have hreadMu := actualBoundaryCircle_scalarPeriodHom S hS anchor side hAb mu hmuSmooth
  have hvalue : actualBoundaryCurveScalarPeriod S side (fun t : ℝ => mu (Circle.exp t)) =
        -((2 * Real.pi) * omega) ∨
      actualBoundaryCurveScalarPeriod S side (fun t : ℝ => mu (Circle.exp t)) =
        ((2 * Real.pi) * omega) :=
    hmuperiod.imp (fun h => hreadMu.symm.trans h) (fun h => hreadMu.symm.trans h)
  rw [hmuC] at hvalue
  exact hvalue

def actualIncomingFiberChart : OrbifoldChart S.bundle nu omega :=
  S.atlas.charts (Completion.innerSurfaceEnd disk (1,⟨2,by norm_num⟩))

include S in
theorem actualIncoming_order_positive : 0 < nu :=
  (actualIncomingFiberChart S).positive_order

theorem actualIncoming_cover_integrality :
    (nu : ℝ) * omega = ((actualIncomingFiberChart S).ell : ℝ) :=
  (actualIncomingFiberChart S).original_cover_integrality

def actualIncomingFrozenScalarPeriod (hAb : AbelianBoundary S) : ℝ :=
  Multiplicative.toAdd
    (actualBoundaryScalarPeriodHom S hS anchor false hAb
      (boundaryComplementMap unknotRepresentative 1)
      (complementMeridian unknotRepresentative))

/-- The sign is the value of the SAME actual frozen-meridian period. It is
not selected as a new frame or a new cap character. -/
theorem actualIncomingFrozenScalarPeriod_sign
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (hAb : AbelianBoundary S) :
    actualIncomingFrozenScalarPeriod S hS anchor hAb = -((2 * Real.pi) * omega) ∨
      actualIncomingFrozenScalarPeriod S hS anchor hAb = ((2 * Real.pi) * omega) := by
  obtain ⟨R,hRpos,hperiod⟩ := exists_actualSmallTube_scalarPeriod_sign
    S hS anchor hR hAb false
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
        (FundamentalGroup.map N 1 positiveClass)) = -((2 * Real.pi) * omega) ∨
      Multiplicative.toAdd
      (actualBoundaryScalarPeriodHom S hS anchor false hAb (N 1)
        (FundamentalGroup.map N 1 positiveClass)) = ((2 * Real.pi) * omega) := by
    have he := hNread.trans (congrArg (actualBoundaryCurveScalarPeriod S false) hNcurve)
    exact (hperiod r hr).imp (fun h => he.trans h) (fun h => he.trans h)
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
  exact hNvalue.imp (fun h => he.trans h) (fun h => he.trans h)

theorem actualIncomingFrozenMeridian_period_zpow (hAb : AbelianBoundary S) (k : ℤ) :
    Multiplicative.toAdd
      (actualBoundaryScalarPeriodHom S hS anchor false hAb
        (boundaryComplementMap unknotRepresentative 1)
        ((complementMeridian unknotRepresentative)^k)) =
      (k : ℝ) * actualIncomingFrozenScalarPeriod S hS anchor hAb := by
  rw [map_zpow]
  change k • actualIncomingFrozenScalarPeriod S hS anchor hAb = _
  exact zsmul_eq_mul _ _

/-- Reuse of the original full-SU(2) integer-period calculation; no
adjoint character is inverted. -/
private theorem incomingMeridian_two_pi_mul_int (k : ℤ) :
    SU2Characters.meridian (2 * Real.pi * (k : ℝ)) = 1 := by
  rw [←circleDiagonal_exp,Circle.exp_two_pi_mul_int,circleDiagonal_one]

/-- The actual incoming chart supplies nu*omega=ell internally. The literal
real period is retained in both geometric orientation cases. -/
theorem actualIncomingFrozenMeridian_nMultiple_fullSU2_trivial
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (hAb : AbelianBoundary S) (k : ℤ) :
    SU2Characters.meridian
      (-Multiplicative.toAdd
        (actualBoundaryScalarPeriodHom S hS anchor false hAb
          (boundaryComplementMap unknotRepresentative 1)
          ((complementMeridian unknotRepresentative)^((nu : ℤ)*k)))) = 1 := by
  let ell := (actualIncomingFiberChart S).ell
  have hInt : (nu : ℝ)*omega=(ell : ℝ) := actualIncoming_cover_integrality S
  rw [actualIncomingFrozenMeridian_period_zpow]
  rcases actualIncomingFrozenScalarPeriod_sign S hS anchor hR hAb with hp | hp
  · rw [hp]
    have ha : -((((nu : ℤ)*k : ℤ) : ℝ) * -((2*Real.pi)*omega)) =
        2*Real.pi*(((ell : ℤ)*k : ℤ) : ℝ) := by
      calc
        _ = 2*Real.pi*((nu : ℝ)*omega)*(k : ℝ) := by push_cast; ring
        _ = _ := by rw [hInt]; push_cast; ring
    rw [ha]
    exact incomingMeridian_two_pi_mul_int ((ell : ℤ)*k)
  · rw [hp]
    have ha : -((((nu : ℤ)*k : ℤ) : ℝ) * ((2*Real.pi)*omega)) =
        2*Real.pi*((-((ell : ℤ)*k) : ℤ) : ℝ) := by
      calc
        _ = -(2*Real.pi*((nu : ℝ)*omega)*(k : ℝ)) := by push_cast; ring
        _ = _ := by rw [hInt]; push_cast; ring
    rw [ha]
    exact incomingMeridian_two_pi_mul_int (-((ell : ℤ)*k))

/-- Every actual incoming boundary loop is a power of the SAME frozen
meridian. Thus its nu-fold repetition has trivial FULL SU(2) holonomy at
every basepoint, without a new cyclicity or loop-kernel premise. -/
theorem actualIncomingLoop_nPower_fullSU2_trivial
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    (hAb : AbelianBoundary S) (b : Complement unknotRepresentative)
    (g : FundamentalGroup (Complement unknotRepresentative) b) :
    SU2Characters.meridian
      (-Multiplicative.toAdd
        (actualBoundaryScalarPeriodHom S hS anchor false hAb b (g^nu))) = 1 := by
  letI := ActualKnotComplementPaths.actualComplement_pathConnected unknotRepresentative
  let a := boundaryComplementMap unknotRepresentative 1
  let p := PathConnectedSpace.somePath a b
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  obtain ⟨k,hk⟩ := incoming_frozen_meridian_generates (e.symm g)
  have hpower : e ((complementMeridian unknotRepresentative)^((nu : ℤ)*k)) = g^nu := by
    calc
      _ = e (((complementMeridian unknotRepresentative)^k)^nu) := by
        congr 1
        rw [mul_comm,zpow_mul,zpow_natCast]
      _ = (e ((complementMeridian unknotRepresentative)^k))^nu := map_pow e _ nu
      _ = g^nu := by rw [hk,e.apply_symm_apply]
  have he := actualBoundaryScalarPeriodHom_basepoint S hS anchor false hAb p
    ((complementMeridian unknotRepresentative)^((nu : ℤ)*k))
  rw [hpower] at he
  rw [he]
  exact actualIncomingFrozenMeridian_nMultiple_fullSU2_trivial S hS anchor hR hAb k

#print axioms exists_actualSmallTube_scalarPeriod_sign
#print axioms actualIncomingFrozenScalarPeriod_sign
#print axioms actualIncomingFrozenMeridian_nMultiple_fullSU2_trivial
#print axioms actualIncomingLoop_nPower_fullSU2_trivial
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryPeriod001
