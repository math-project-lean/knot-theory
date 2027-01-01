import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02ActualDiagonalTransversality
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance cp046ZeroBallAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp046ZeroBallAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp046ZeroBallAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp046ZeroBallAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp046ZeroBallAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp046ZeroBallAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
open NE01 GC03 GC04 Filter
open scoped Topology unitInterval
local notation "U₀" => actualOriginalTubeCore x d n S hn D7 g D5
local notation "σ₀" => actualOriginalNormalSection x d n S hn D7
local notation "A₀" => TE09ActualNormal.normalAtlas x d n S hn D7
private abbrev cp046Basis : Module.Basis (Fin 2) ℝ V2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
local notation "E₂" => cp046Basis
local notation "F4" => (V2 × V2)
local instance cp046CompactSigma : CompactSpace Sigma := (GP031067.actual_closed_surface_law x d n S).1
local instance cp046HausdorffSigma : T2Space Sigma := GP031054.originalSigmaHausdorff x d S.completion

/-- Exact affine homotopy from the normal defining coordinate to its linearization. -/
def actualDiagonalLinearizingHomotopy (ψ : F4 → F4) (B : F4 →L[ℝ] F4) (s : ℝ) (w : F4) : F4 :=
  B w + (1-s) • (ψ w - B w)

private theorem cp046_error_and_coercivity
    (ψ : F4 → F4) (B : F4 →L[ℝ] F4)
    (hB : LinearMap.det B.toLinearMap ≠ 0) (h0 : ψ 0 = 0) (hψ : HasFDerivAt ψ B 0) :
    ∃ c : ℝ, 0 < c ∧
      (∀ w : F4, c * ‖w‖ ≤ ‖B w‖) ∧
      (∀ᶠ w : F4 in 𝓝 0, ‖ψ w - B w‖ ≤ (c/2) * ‖w‖) := by
  have hker : B.toLinearMap.ker = ⊥ := by
    by_contra h
    exact hB (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hBi : Function.Injective B.toLinearMap := LinearMap.ker_eq_bot.mp hker
  let J : F4 ≃L[ℝ] F4 :=
    (LinearEquiv.ofBijective B.toLinearMap ⟨hBi,LinearMap.surjective_of_injective hBi⟩).toContinuousLinearEquiv
  let a : ℝ := ‖J.symm.toContinuousLinearMap‖ + 1
  let c : ℝ := 1/a
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := div_pos (by norm_num) ha
  refine ⟨c,hc,?_,?_⟩
  · intro w
    have hJ : J w = B w := rfl
    have h₁ : ‖w‖ ≤ ‖J.symm.toContinuousLinearMap‖ * ‖B w‖ := by
      have h := J.symm.toContinuousLinearMap.le_opNorm (J w)
      change ‖J.symm (J w)‖ ≤ ‖J.symm.toContinuousLinearMap‖ * ‖J w‖ at h
      rw [J.symm_apply_apply,hJ] at h
      exact h
    have h₂ : ‖w‖ ≤ a * ‖B w‖ := h₁.trans
      (mul_le_mul_of_nonneg_right (by dsimp [a]; linarith) (norm_nonneg _))
    calc
      c * ‖w‖ = ‖w‖ / a := by simp [c,div_eq_mul_inv,mul_comm]
      _ ≤ ‖B w‖ := (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using h₂)
  · have h := hψ.isLittleO.bound (c := c/2) (half_pos hc)
    simpa only [h0,sub_zero] using h

private theorem cp046_ball_lower
    (ψ : F4 → F4) (B : F4 →L[ℝ] F4) {c s : ℝ} {w : F4}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hB : c * ‖w‖ ≤ ‖B w‖)
    (he : ‖ψ w - B w‖ ≤ (c/2) * ‖w‖) :
    (c/2) * ‖w‖ ≤ ‖actualDiagonalLinearizingHomotopy ψ B s w‖ := by
  let v := (1-s) • (ψ w - B w)
  have hv : ‖v‖ ≤ (c/2) * ‖w‖ := by
    change ‖(1-s) • (ψ w - B w)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans he
  have hz : ‖B w‖ ≤ ‖B w + v‖ + ‖v‖ := by
    have h := norm_sub_le (B w + v) v
    rwa [add_sub_cancel_right] at h
  change (c/2) * ‖w‖ ≤ ‖B w + v‖
  linarith

/-- The following source and ambient charts are actual original charts, not a replacement normal geometry. -/
def actualDiagonalCenteredSource (y : Sigma) (j : (A₀).Index) (w : F4) : Sigma × Sigma :=
  let a := ((A₀).chart j).base
  (a.symm (w.1 + a y),a.symm (w.2 + a y))

def actualDiagonalDefiningCoordinate (t : ℝ) (y : Sigma) (j : (A₀).Index)
    (C : V4 ≃L[ℝ] F4) (w : F4) : F4 :=
  let k := chartAt V4 (y.val : X)
  let z := actualNormalGraphDiagonalMap x d n S hn D7 g D5 t
    (actualDiagonalCenteredSource x d n S hn D7 y j w)
  C (k z.2 - k z.1)

set_option maxHeartbeats 1500000 in
def actualDiagonalZeroBallChartLaws (t : ℝ) (y : (TE09.actual x d n S hn D7).2.Z) (j : (A₀).Index) (r : ℝ) : Prop :=
  (y.val ∈ ((A₀).chart j).base.source) ∧
  (0 < r) ∧
  (actualDiagonalCenteredSource x d n S hn D7 y.val j 0 = (y.val,y.val)) ∧
  (∀ w ∈ Metric.closedBall (0 : F4) r,
    let a := ((A₀).chart j).base
    let k := chartAt V4 (y.val.val : X)
    let z := actualNormalGraphDiagonalMap x d n S hn D7 g D5 t
      (actualDiagonalCenteredSource x d n S hn D7 y.val j w)
    w.1 + a y.val ∈ a.target ∧ w.2 + a y.val ∈ a.target ∧ z.1 ∈ k.source ∧ z.2 ∈ k.source) ∧
  (Set.InjOn (actualDiagonalCenteredSource x d n S hn D7 y.val j) (Metric.closedBall (0 : F4) r))

set_option maxHeartbeats 1500000 in
def actualDiagonalZeroBallOrientedJetLaws (t : ℝ) (y : (TE09.actual x d n S hn D7).2.Z) (j : (A₀).Index) (E : F4 ≃ₗ[ℝ] V4) (C : V4 ≃L[ℝ] F4) (B : F4 →L[ℝ] F4) : Prop :=
  ((actualGP02 x d n S).positive y.val.val
      (fun k : Fin 4 => E (((Module.Basis.prod E₂ E₂).reindex finSumFinEquiv) k))) ∧
  (let a := (A₀).chart j
    let af : TE09.SmoothBaseChart Sigma := ⟨a.base,a.base_smooth⟩
    actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y.val
      (fun k => (af.tangentFrame y.val).symm (E₂ k))) ∧
  (∀ v : V4,
    let k := chartAt V4 (y.val.val : X)
    let K : V4 →L[ℝ] V4 := mfderiv I4 I4 (⇑k) y.val.val
    C (K v) = E.symm v) ∧
  (actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y.val j C 0 = 0) ∧
  (HasFDerivAt (actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y.val j C) B 0) ∧
  (let a := (A₀).chart j
    let af : TE09.SmoothBaseChart Sigma := ⟨a.base,a.base_smooth⟩
    let b := (af.tangentFrame y.val).symm.toContinuousLinearMap
    let DF : F4 →L[ℝ] (V4 × V4) :=
      mfderiv (ModelWithCorners.prod I2 I2) (ModelWithCorners.prod I4 I4)
        (actualNormalGraphDiagonalMap x d n S hn D7 g D5 t) (y.val,y.val)
    ∀ w : F4, B w = E.symm (actualDiagonalTangentDifference (DF ((b.prodMap b) w)))) ∧
  (LinearMap.det B.toLinearMap =
    t^2 * (fderiv ℝ (((A₀).chart j).coefficient σ₀) (((A₀).chart j).base y.val)).det) ∧
  (LinearMap.det B.toLinearMap ≠ 0) ∧
  (SignType.sign (LinearMap.det B.toLinearMap) =
    SignType.sign ((TE09.actual x d n S hn D7).2.verticalDerivative y).det)

set_option maxHeartbeats 1500000 in
def actualDiagonalZeroBallMetricLaws (t : ℝ) (y : (TE09.actual x d n S hn D7).2.Z) (j : (A₀).Index) (C : V4 ≃L[ℝ] F4) (B : F4 →L[ℝ] F4) (r c : ℝ) : Prop :=
  (0 < c) ∧
  (ContinuousOn (actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y.val j C)
      (Metric.closedBall (0 : F4) r)) ∧
  (∀ w ∈ Metric.closedBall (0 : F4) r,
    ‖actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y.val j C w - B w‖ ≤ (c/2) * ‖w‖) ∧
  (∀ w ∈ Metric.closedBall (0 : F4) r, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (c/2) * ‖w‖ ≤
      ‖actualDiagonalLinearizingHomotopy (actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y.val j C) B s w‖)

structure DiagonalZeroBallCoordinates (J : Type*) where
  j : J
  E : F4 ≃ₗ[ℝ] V4
  C : V4 ≃L[ℝ] F4
  B : F4 →L[ℝ] F4
  r : ℝ
  c : ℝ

/-- Exact original chart-ball data and all retained chart, derivative and norm laws. -/
abbrev ActualDiagonalZeroBall (t : ℝ) (y : (TE09.actual x d n S hn D7).2.Z) :=
  { b : DiagonalZeroBallCoordinates ((A₀).Index) //
    actualDiagonalZeroBallChartLaws x d n S hn D7 g D5 t y b.j b.r ∧
    actualDiagonalZeroBallOrientedJetLaws x d n S hn D7 g D5 t y b.j b.E b.C b.B ∧
    actualDiagonalZeroBallMetricLaws x d n S hn D7 g D5 t y b.j b.C b.B b.r b.c }

section
variable {x d n S hn D7 g D5}
theorem ActualDiagonalZeroBall.chartsValid {t : ℝ} {y : (TE09.actual x d n S hn D7).2.Z}
    (b : ActualDiagonalZeroBall x d n S hn D7 g D5 t y) :
    ∀ w ∈ Metric.closedBall (0 : F4) b.1.r,
    let a := ((A₀).chart b.1.j).base
    let k := chartAt V4 (y.val.val : X)
    let z := actualNormalGraphDiagonalMap x d n S hn D7 g D5 t
      (actualDiagonalCenteredSource x d n S hn D7 y.val b.1.j w)
    w.1 + a y.val ∈ a.target ∧ w.2 + a y.val ∈ a.target ∧ z.1 ∈ k.source ∧ z.2 ∈ k.source :=
  b.property.1.2.2.2.1

theorem ActualDiagonalZeroBall.hc {t : ℝ} {y : (TE09.actual x d n S hn D7).2.Z}
    (b : ActualDiagonalZeroBall x d n S hn D7 g D5 t y) : 0 < b.1.c :=
  b.property.2.2.1

theorem ActualDiagonalZeroBall.continuousOnBall {t : ℝ} {y : (TE09.actual x d n S hn D7).2.Z}
    (b : ActualDiagonalZeroBall x d n S hn D7 g D5 t y) :
    ContinuousOn (actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y.val b.1.j b.1.C)
      (Metric.closedBall (0 : F4) b.1.r) :=
  b.property.2.2.2.1

theorem ActualDiagonalZeroBall.lowerBound {t : ℝ} {y : (TE09.actual x d n S hn D7).2.Z}
    (b : ActualDiagonalZeroBall x d n S hn D7 g D5 t y) :
    ∀ w ∈ Metric.closedBall (0 : F4) b.1.r, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (b.1.c/2) * ‖w‖ ≤
      ‖actualDiagonalLinearizingHomotopy (actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y.val b.1.j b.1.C) b.1.B s w‖ :=
  b.property.2.2.2.2.2

end

set_option maxHeartbeats 1800000 in
/-- Shrink the original calibrated coordinate at one genuine paired old zero. -/
theorem actualDiagonalZeroBall_in
    (t : ℝ) (Y : (TE09.actual x d n S hn D7).2.Z)
    (hSign : ActualNormalGraphDiagonalSigned x d n S hn D7 g D5 t Y.val
      (((TE09.actual x d n S hn D7).2.mem_zeros Y.val).mpr Y.property))
    (hGzero : actualScaledNormalGraph x d n S hn D7 g D5 t Y.val = Y.val.val)
    (hiSmooth : ContMDiff I2 I4 ∞ (Subtype.val : Sigma → X))
    (hgSmooth : ContMDiff I2 I4 ∞ (actualScaledNormalGraph x d n S hn D7 g D5 t))
    (O : Set (Sigma × Sigma)) (hO : IsOpen O) (hyO : (Y.val,Y.val) ∈ O) :
    ∃ b₀ : ActualDiagonalZeroBall x d n S hn D7 g D5 t Y,
      actualDiagonalCenteredSource x d n S hn D7 Y.val b₀.1.j ''
        Metric.closedBall (0 : F4) b₀.1.r ⊆ O := by
  obtain ⟨j,hj,E,hE,hb,_,hdet,hnz,hs⟩ := hSign
  let y : Sigma := Y.val
  let p : X := y.val
  let a := (A₀).chart j
  let af : TE09.SmoothBaseChart Sigma := ⟨a.base,a.base_smooth⟩
  let b : V2 →L[ℝ] V2 := (af.tangentFrame y).symm.toContinuousLinearMap
  let q : V2 := a.base y
  let k : OpenPartialHomeomorph X V4 := chartAt V4 p
  let i : Sigma → X := Subtype.val
  let G := actualScaledNormalGraph x d n S hn D7 g D5 t
  let F := actualNormalGraphDiagonalMap x d n S hn D7 g D5 t
  let wS := actualDiagonalCenteredSource x d n S hn D7 y j
  let K : V4 →L[ℝ] V4 := mfderiv I4 I4 (⇑k) p
  let Di : V2 →L[ℝ] V4 := mfderiv I2 I4 i y
  let Dg : V2 →L[ℝ] V4 := mfderiv I2 I4 G y
  let DF : F4 →L[ℝ] (V4 × V4) :=
    mfderiv (ModelWithCorners.prod I2 I2) (ModelWithCorners.prod I4 I4) F (y,y)
  let M := b.prodMap b
  let R : F4 →L[ℝ] V4 :=
    ((ContinuousLinearMap.snd ℝ V4 V4) - (ContinuousLinearMap.fst ℝ V4 V4)).comp (DF.comp M)
  let B : F4 →L[ℝ] F4 := E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp R
  have hq : q ∈ a.base.target := a.base.map_source hj
  have hq₀ : a.base.symm q = y := a.base.left_inv hj
  have hp : p ∈ k.source := mem_chart_source V4 p
  have hk : k.MDifferentiable I4 I4 := mdifferentiable_chart p
  have hKbij : Function.Bijective K := hk.mfderiv_bijective hp
  let Kₑ : V4 ≃L[ℝ] V4 := (LinearEquiv.ofBijective K.toLinearMap hKbij).toContinuousLinearEquiv
  let C : V4 ≃L[ℝ] F4 := Kₑ.symm.trans E.symm.toContinuousLinearEquiv
  have hC (v : V4) : C (K v) = E.symm v := by
    change E.symm (Kₑ.symm (Kₑ v)) = E.symm v
    rw [Kₑ.symm_apply_apply]
  let ψ := actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y j C
  have h0 : wS 0 = (y,y) := by
    change (a.base.symm ((0 : V2)+q),a.base.symm ((0 : V2)+q)) = _
    rw [zero_add,hq₀]
  have hG0 : G y = p := hGzero
  have hz : ψ 0 = 0 := by
    change C (k ((F (wS 0)).2) - k ((F (wS 0)).1)) = 0
    rw [h0]
    change C (k (G y) - k p) = 0
    rw [hG0,sub_self,map_zero]
  have hI : MDifferentiableAt I2 I4 i y := (hiSmooth y).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt I2 I4 G y := (hgSmooth y).mdifferentiableAt (by simp)
  have hDF : DF = Di.prodMap Dg := mfderiv_prodMap (p := (y,y)) hI hG
  have hA : HasMFDerivAt I2 I2 (⇑a.base.symm) q b := by
    have hh : b = (show V2 →L[ℝ] V2 from mfderiv I2 I2 (⇑a.base.symm) q) :=
      af.tangentFrame_symm_eq hj
    rw [hh]
    exact ((contMDiffAt_symm_of_mem_maximalAtlas a.base_smooth hq).mdifferentiableAt (by simp)).hasMFDerivAt
  have hIa : HasMFDerivAt I2 I4 i (a.base.symm q) Di := by
    rw [hq₀]; exact hI.hasMFDerivAt
  have hGa : HasMFDerivAt I2 I4 G (a.base.symm q) Dg := by
    rw [hq₀]; exact hG.hasMFDerivAt
  have hKi : HasMFDerivAt I4 I4 (⇑k) (i (a.base.symm q)) K := by
    rw [hq₀]
    exact (hk.mdifferentiableAt hp).hasMFDerivAt
  have hKg : HasMFDerivAt I4 I4 (⇑k) (G (a.base.symm q)) K := by
    rw [hq₀,hG0]
    exact (hk.mdifferentiableAt hp).hasMFDerivAt
  have hfi : HasFDerivAt (fun v : V2 => k (i (a.base.symm v))) (K.comp (Di.comp b)) q :=
    (hKi.comp q (hIa.comp q hA)).hasFDerivAt
  have hfg : HasFDerivAt (fun v : V2 => k (G (a.base.symm v))) (K.comp (Dg.comp b)) q :=
    (hKg.comp q (hGa.comp q hA)).hasFDerivAt
  let tr₁ : F4 → V2 := fun w => w.1+q
  let tr₂ : F4 → V2 := fun w => w.2+q
  have ht₁ : HasFDerivAt tr₁ (ContinuousLinearMap.fst ℝ V2 V2) 0 :=
    ((ContinuousLinearMap.fst ℝ V2 V2).hasFDerivAt).add_const q
  have ht₂ : HasFDerivAt tr₂ (ContinuousLinearMap.snd ℝ V2 V2) 0 :=
    ((ContinuousLinearMap.snd ℝ V2 V2).hasFDerivAt).add_const q
  have htr₁ : tr₁ 0 = q := zero_add q
  have htr₂ : tr₂ 0 = q := zero_add q
  have hh₁ : HasFDerivAt (fun v : V2 => k (i (a.base.symm v))) (K.comp (Di.comp b)) (tr₁ 0) :=
    htr₁.symm ▸ hfi
  have hh₂ : HasFDerivAt (fun v : V2 => k (G (a.base.symm v))) (K.comp (Dg.comp b)) (tr₂ 0) :=
    htr₂.symm ▸ hfg
  let D₀ : F4 →L[ℝ] V4 :=
    (K.comp (Dg.comp b)).comp (ContinuousLinearMap.snd ℝ V2 V2) -
      (K.comp (Di.comp b)).comp (ContinuousLinearMap.fst ℝ V2 V2)
  have hd₀ : HasFDerivAt
      (fun w : F4 => k ((F (wS w)).2) - k ((F (wS w)).1)) D₀ 0 :=
    (hh₂.comp 0 ht₂).sub (hh₁.comp 0 ht₁)
  have hEq : C.toContinuousLinearMap.comp D₀ = B := by
    apply ContinuousLinearMap.ext
    intro w
    change C (K (Dg (b w.2)) - K (Di (b w.1))) = E.symm (R w)
    rw [← K.map_sub,hC]
    congr 1
    change _ = (DF (M w)).2 - (DF (M w)).1
    rw [hDF]
    rfl
  have hd : HasFDerivAt ψ B 0 := by
    rw [← hEq]
    exact (C.toContinuousLinearMap.hasFDerivAt).comp 0 hd₀
  have hdetB : LinearMap.det B.toLinearMap =
      t^2 * (fderiv ℝ (a.coefficient σ₀) q).det := hdet
  have hB0 : LinearMap.det B.toLinearMap ≠ 0 := hnz
  obtain ⟨c,hc,hLin,hErr⟩ := cp046_error_and_coercivity ψ B hB0 hz hd
  have ha1 : ContinuousAt (a.base.symm ∘ tr₁) 0 := by
    have hA0 : ContinuousAt (⇑a.base.symm) (tr₁ 0) := by
      rw [htr₁]
      exact a.base.symm.continuousAt hq
    exact hA0.comp ht₁.continuousAt
  have ha2 : ContinuousAt (a.base.symm ∘ tr₂) 0 := by
    have hA0 : ContinuousAt (⇑a.base.symm) (tr₂ 0) := by
      rw [htr₂]
      exact a.base.symm.continuousAt hq
    exact hA0.comp ht₂.continuousAt
  have hws : ContinuousAt wS 0 := ha1.prodMk ha2
  have hFF : Continuous F := hiSmooth.continuous.prodMap hgSmooth.continuous
  have hww : ContinuousAt (F ∘ wS) 0 := hFF.continuousAt.comp hws
  have hww₀ : (F ∘ wS) 0 = (p,p) := by
    change F (wS 0) = _
    rw [h0]
    change (p,G y) = _
    rw [hG0]
  have hNear : ∀ᶠ w in 𝓝 (0 : F4),
      (tr₁ w ∈ a.base.target ∧ tr₂ w ∈ a.base.target) ∧
      (((F (wS w)).1 ∈ k.source ∧ (F (wS w)).2 ∈ k.source) ∧ wS w ∈ O) := by
    have ht₁' : ∀ᶠ w in 𝓝 (0 : F4), tr₁ w ∈ a.base.target :=
      ht₁.continuousAt.eventually (a.base.open_target.mem_nhds (htr₁.symm ▸ hq))
    have ht₂' : ∀ᶠ w in 𝓝 (0 : F4), tr₂ w ∈ a.base.target :=
      ht₂.continuousAt.eventually (a.base.open_target.mem_nhds (htr₂.symm ▸ hq))
    have hK : ∀ᶠ w in 𝓝 (0 : F4), (F ∘ wS) w ∈ k.source ×ˢ k.source :=
      hww.eventually ((k.open_source.prod k.open_source).mem_nhds (hww₀.symm ▸ ⟨hp,hp⟩))
    have hO' : ∀ᶠ w in 𝓝 (0 : F4), wS w ∈ O :=
      hws.eventually (hO.mem_nhds (h0.symm ▸ hyO))
    exact (ht₁'.and ht₂').and (hK.and hO')
  obtain ⟨ε,hε,hεg⟩ := Metric.eventually_nhds_iff_ball.mp (hNear.and hErr)
  let r : ℝ := ε/2
  have hr : 0 < r := half_pos hε
  have hClose (w : F4) (hw : w ∈ Metric.closedBall 0 r) :=
    hεg w (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (half_lt_self hε)))
  have hCon : ContinuousOn ψ (Metric.closedBall 0 r) := by
    intro w hw
    have H := (hClose w hw).1
    have U1 : ContinuousAt (a.base.symm ∘ tr₁) w := (a.base.symm.continuousAt H.1.1).comp
      ((continuous_fst.add continuous_const).continuousAt)
    have U2 : ContinuousAt (a.base.symm ∘ tr₂) w := (a.base.symm.continuousAt H.1.2).comp
      ((continuous_snd.add continuous_const).continuousAt)
    have hPair : ContinuousAt (F ∘ wS) w := hFF.continuousAt.comp (U1.prodMk U2)
    have V1 : ContinuousAt (fun z : F4 => k ((F (wS z)).1)) w :=
      ContinuousAt.comp (f := fun v : F4 => (F (wS v)).1) (g := ⇑k)
        (k.continuousAt H.2.1.1) hPair.fst
    have V2' : ContinuousAt (fun z : F4 => k ((F (wS z)).2)) w :=
      ContinuousAt.comp (f := fun v : F4 => (F (wS v)).2) (g := ⇑k)
        (k.continuousAt H.2.1.2) hPair.snd
    exact (C.continuous.continuousAt.comp (V2'.sub V1)).continuousWithinAt
  have hInj : Set.InjOn wS (Metric.closedBall 0 r) := by
    intro v hv w hw he
    have h₁ := a.base.symm.injOn (hClose v hv).1.1.1 (hClose w hw).1.1.1 (congrArg Prod.fst he)
    have h₂ := a.base.symm.injOn (hClose v hv).1.1.2 (hClose w hw).1.1.2 (congrArg Prod.snd he)
    exact Prod.ext (add_right_cancel h₁) (add_right_cancel h₂)
  let data : DiagonalZeroBallCoordinates ((A₀).Index) := ⟨j,E,C,B,r,c⟩
  let ball : ActualDiagonalZeroBall x d n S hn D7 g D5 t Y :=
    ⟨data,⟨hj,hr,h0,(fun w hw =>
        ⟨(hClose w hw).1.1.1,(hClose w hw).1.1.2,(hClose w hw).1.2.1.1,(hClose w hw).1.2.1.2⟩),hInj⟩,
      ⟨hE,hb,hC,hz,hd,(fun _ => rfl),hdetB,hB0,hs⟩,
      ⟨hc,hCon,(fun w hw => (hClose w hw).2),
        fun w hw s hss => cp046_ball_lower ψ B hss (hLin w) (hClose w hw).2⟩⟩
  exact ⟨ball,by rintro _ ⟨w,hw,rfl⟩; exact (hClose w hw).1.2.2⟩


@[simp] theorem actualDiagonalLinearizingHomotopy_zero (ψ : F4 → F4) (B : F4 →L[ℝ] F4) (w : F4) :
    actualDiagonalLinearizingHomotopy ψ B 0 w = ψ w := by
  rw [actualDiagonalLinearizingHomotopy,sub_zero,one_smul]
  abel

@[simp] theorem actualDiagonalLinearizingHomotopy_one (ψ : F4 → F4) (B : F4 →L[ℝ] F4) (w : F4) :
    actualDiagonalLinearizingHomotopy ψ B 1 w = B w := by
  rw [actualDiagonalLinearizingHomotopy,sub_self,zero_smul,add_zero]

/-- The actual coordinate vanishes exactly when its actual two points meet in the diagonal. -/
theorem actualDiagonalZeroBall_zero_iff
    (t : ℝ) (Y : (TE09.actual x d n S hn D7).2.Z)
    (b : ActualDiagonalZeroBall x d n S hn D7 g D5 t Y) (w : F4)
    (hw : w ∈ Metric.closedBall (0 : F4) b.1.r) :
    let q := actualNormalGraphDiagonalMap x d n S hn D7 g D5 t
      (actualDiagonalCenteredSource x d n S hn D7 Y.val b.1.j w)
    actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t Y.val b.1.j b.1.C w = 0 ↔ q.1 = q.2 := by
  let q := actualNormalGraphDiagonalMap x d n S hn D7 g D5 t
    (actualDiagonalCenteredSource x d n S hn D7 Y.val b.1.j w)
  let k := chartAt V4 (Y.val.val : X)
  have hp := b.chartsValid w hw
  change b.1.C (k q.2 - k q.1) = 0 ↔ q.1 = q.2
  constructor
  · intro h
    have hsub : k q.2 - k q.1 = 0 := b.1.C.injective (h.trans b.1.C.map_zero.symm)
    exact (k.injOn hp.2.2.2 hp.2.2.1 (sub_eq_zero.mp hsub)).symm
  · intro h
    rw [h,sub_self,map_zero]

/-- Jointly continuous lift into the punctured normal coordinate space, not merely
a collection of pointwise paths. The endpoint formulas are definitional up to the shown identities. -/
theorem actualDiagonalZeroBall_puncturedHomotopy
    (t : ℝ) (Y : (TE09.actual x d n S hn D7).2.Z)
    (b : ActualDiagonalZeroBall x d n S hn D7 g D5 t Y) :
    let P : Set F4 := {w | w ∈ Metric.closedBall (0 : F4) b.1.r ∧ w ≠ 0}
    let ψ := actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t Y.val b.1.j b.1.C
    ∃ H : C(↑unitInterval × P,{v : F4 // v ≠ 0}),
      (∀ s : ↑unitInterval, ∀ w : P, (H (s,w)).val = actualDiagonalLinearizingHomotopy ψ b.1.B s.val w.val) ∧
      (∀ w : P, (H (0,w)).val = ψ w.val) ∧ (∀ w : P, (H (1,w)).val = b.1.B w.val) := by
  let P : Set F4 := {w | w ∈ Metric.closedBall (0 : F4) b.1.r ∧ w ≠ 0}
  let ψ := actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t Y.val b.1.j b.1.C
  let K : ↑unitInterval × P → F4 := fun p => actualDiagonalLinearizingHomotopy ψ b.1.B p.1.val p.2.val
  have Hψ : Continuous (fun w : P => ψ w.val) :=
    continuousOn_iff_continuous_domRestrict.mp (b.continuousOnBall.mono fun _ hw => hw.1)
  have Hsub : Continuous (fun p : ↑unitInterval × P => p.2.val) := continuous_subtype_val.comp continuous_snd
  have HB : Continuous (fun p : ↑unitInterval × P => b.1.B p.2.val) := b.1.B.continuous.comp Hsub
  have HT : Continuous (fun p : ↑unitInterval × P => (1 : ℝ) - p.1.val) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  have HK : Continuous K := HB.add (HT.smul ((Hψ.comp continuous_snd).sub HB))
  have hNZ (p : ↑unitInterval × P) : K p ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (half_pos b.hc) (norm_pos_iff.mpr p.2.property.2)).trans_le
      (b.lowerBound p.2.val p.2.property.1 p.1.val p.1.property))
  let H : C(↑unitInterval × P,{v : F4 // v ≠ 0}) :=
    ⟨fun p => ⟨K p,hNZ p⟩,HK.subtype_mk hNZ⟩
  refine ⟨H,fun _ _ => rfl,?_,?_⟩
  · intro w
    change actualDiagonalLinearizingHomotopy ψ b.1.B 0 w.val = ψ w.val
    exact actualDiagonalLinearizingHomotopy_zero ψ b.1.B w.val
  · intro w
    change actualDiagonalLinearizingHomotopy ψ b.1.B 1 w.val = b.1.B w.val
    exact actualDiagonalLinearizingHomotopy_one ψ b.1.B w.val

/-- A pairwise disjoint finite family of actual isolated positive chart balls
at the exact old TE09 zero set. No degree or intersection form is asserted. -/
theorem actualNormalGraphDiagonal_disjointZeroBalls :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
    ∃ B : ∀ y : (TE09.actual x d n S hn D7).2.Z, ActualDiagonalZeroBall x d n S hn D7 g D5 t y,
      (Set.univ : Set (TE09.actual x d n S hn D7).2.Z).PairwiseDisjoint (fun y =>
        actualDiagonalCenteredSource x d n S hn D7 y.val (B y).1.j ''
          Metric.closedBall (0 : F4) (B y).1.r) := by
  obtain ⟨r₀,hr₀,hSign⟩ := actualNormalGraphDiagonal_transverseSigned x d n S hn D7 g D5
  obtain ⟨r₁,hr₁,_,hSm,_,hHit⟩ := actualNormalGraph_smoothHomotopy_hits x d n S hn D7 g D5
  have h0 : actualScaledNormalGraph x d n S hn D7 g D5 0 = (Subtype.val : Sigma → X) := by
    funext y
    change (U₀).endpoint y ((0 : ℝ) • σ₀ y) = y.val
    rw [zero_smul]
    exact (actualOriginalTubeCore_certified x d n S hn D7 g D5).2.2.2.1 y
  have hiSm : ContMDiff I2 I4 ∞ (Subtype.val : Sigma → X) := by
    rw [← h0]
    exact hSm 0 ⟨le_rfl,hr₁.le⟩
  refine ⟨min r₀ r₁,lt_min hr₀ hr₁,?_⟩
  intro t ht htr
  have ht₀ := htr.trans (min_le_left r₀ r₁)
  have ht₁ := htr.trans (min_le_right r₀ r₁)
  have hSigned := (hSign t ht ht₀).2.2.2.2
  let Z := (TE09.actual x d n S hn D7).2.Z
  let Zf : Set Sigma := ↑((TE09.actual x d n S hn D7).2.zeros)
  let H : Set (Sigma × Sigma) := (fun y => (y,y)) '' Zf
  have hZf : Zf.Finite := (TE09.actual x d n S hn D7).2.zeros.finite_toSet
  have hFin : H.Finite := hZf.image _
  obtain ⟨O,hO,hSep⟩ := hFin.t2_separation
  have hmem (y : Z) : y.val ∈ Zf :=
    ((TE09.actual x d n S hn D7).2.mem_zeros y.val).mpr y.property
  have hBall (y : Z) :
      ∃ b : ActualDiagonalZeroBall x d n S hn D7 g D5 t y,
      actualDiagonalCenteredSource x d n S hn D7 y.val b.1.j ''
        Metric.closedBall (0 : F4) b.1.r ⊆ O (y.val,y.val) := by
    have hG := (hHit t ht ht₁ y.val y.val).mpr ⟨rfl,hmem y⟩
    exact actualDiagonalZeroBall_in x d n S hn D7 g D5 t y (hSigned y.val (hmem y)) hG hiSm
      (hSm t ⟨ht.le,ht₁⟩) (O (y.val,y.val)) (hO _).2 (hO _).1
  choose B hB using hBall
  refine ⟨B,?_⟩
  intro y _ z _ hne
  have hp (y : Z) : (y.val,y.val) ∈ H := ⟨y.val,hmem y,rfl⟩
  have hd : (y.val,y.val) ≠ (z.val,z.val) :=
    fun e => hne (Subtype.ext (congrArg Prod.fst e))
  exact (hSep (hp y) (hp z) hd).mono (hB y) (hB z)

#print axioms actualDiagonalZeroBall_in
#print axioms actualDiagonalZeroBall_zero_iff
#print axioms actualDiagonalZeroBall_puncturedHomotopy
#print axioms actualNormalGraphDiagonal_disjointZeroBalls
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
