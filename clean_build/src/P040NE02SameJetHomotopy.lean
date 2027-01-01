import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02ActualDiagonalZeroBalls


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
local instance cp047SameJetAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp047SameJetAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp047SameJetAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp047SameJetAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp047SameJetAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp047SameJetAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)




set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology unitInterval
local notation "F4" => (V2 × V2)

set_option maxHeartbeats 2000000 in
/-- A second actual normal coordinate with the CP046 first jet is connected to
the retained defining coordinate by a homotopy of balls and punctures. The
constant and lower bound come from the same old ball, not another zero set.
A later caller must produce the actual DG02 log-coordinate first jet. -/
theorem actualDiagonalZeroBall_sameJetPairHomotopy
    (t : ℝ) (Y : (TE09.actual x d n S hn D7).2.Z)
    (b : ActualDiagonalZeroBall x d n S hn D7 g D5 t Y)
    (χ : F4 → F4) (hzero : χ 0 = 0) (hχ : HasFDerivAt χ b.1.B 0)
    (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ b.1.r)
    (hχcont : ContinuousOn χ (Metric.closedBall (0 : F4) ρ)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧
      let P := Metric.closedBall (0 : F4) r
      let ψ := actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t Y.val b.1.j b.1.C
      ∃ H : C(↑unitInterval × P,F4),
        (∀ w : P, H (0,w) = ψ w.val) ∧
        (∀ w : P, H (1,w) = χ w.val) ∧
        (∀ s : ↑unitInterval, ∀ w : P, (b.1.c/4)*‖w.val‖ ≤ ‖H (s,w)‖) := by
  let δ : ℝ := b.1.c/4
  have hδ : 0 < δ := div_pos b.hc (by norm_num)
  have he : ∀ᶠ w : F4 in 𝓝 0, ‖χ w - b.1.B w‖ ≤ δ * ‖w‖ := by
    have h := hχ.isLittleO.bound (c := δ) hδ
    simpa only [hzero,sub_zero] using h
  obtain ⟨ε,hε,hεin⟩ := Metric.mem_nhds_iff.mp he
  let r := min ρ (ε/2)
  have hr : 0 < r := lt_min hρ (half_pos hε)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hhalf : r < ε := (min_le_right _ _).trans_lt (by linarith)
  let P := Metric.closedBall (0 : F4) r
  let ψ := actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t Y.val b.1.j b.1.C
  have hsubρ : P ⊆ Metric.closedBall (0 : F4) ρ := by
    intro w hw
    exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hw).trans hrρ)
  have hsubold : P ⊆ Metric.closedBall (0 : F4) b.1.r := by
    intro w hw
    exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hsubρ hw)).trans hρr)
  have herr (w : P) : ‖χ w.val - b.1.B w.val‖ ≤ δ * ‖w.val‖ :=
    hεin (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp w.property).trans_lt hhalf))
  let K : ↑unitInterval × P → F4 := fun p =>
    actualDiagonalLinearizingHomotopy ψ b.1.B p.1.val p.2.val +
      p.1.val • (χ p.2.val - b.1.B p.2.val)
  have Hψ : Continuous (fun w : P => ψ w.val) :=
    continuousOn_iff_continuous_domRestrict.mp (b.continuousOnBall.mono hsubold)
  have Hχ : Continuous (fun w : P => χ w.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hχcont.mono hsubρ)
  have Hval : Continuous (fun p : ↑unitInterval × P => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have HB : Continuous (fun p : ↑unitInterval × P => b.1.B p.2.val) :=
    b.1.B.continuous.comp Hval
  have HT : Continuous (fun p : ↑unitInterval × P => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have HK : Continuous K := by
    unfold K actualDiagonalLinearizingHomotopy
    exact (HB.add ((continuous_const.sub HT).smul ((Hψ.comp continuous_snd).sub HB))).add
      (HT.smul ((Hχ.comp continuous_snd).sub HB))
  let H : C(↑unitInterval × P,F4) := ⟨K,HK⟩
  refine ⟨r,hr,hrρ,H,?_,?_,?_⟩
  · intro w
    change actualDiagonalLinearizingHomotopy ψ b.1.B 0 w.val +
        (0 : ℝ) • (χ w.val - b.1.B w.val) = ψ w.val
    rw [actualDiagonalLinearizingHomotopy_zero,zero_smul,add_zero]
  · intro w
    change actualDiagonalLinearizingHomotopy ψ b.1.B 1 w.val +
        (1 : ℝ) • (χ w.val - b.1.B w.val) = χ w.val
    rw [actualDiagonalLinearizingHomotopy_one,one_smul]
    abel
  · intro s w
    let L := actualDiagonalLinearizingHomotopy ψ b.1.B s.val w.val
    let v := s.val • (χ w.val - b.1.B w.val)
    have hL : (b.1.c/2)*‖w.val‖ ≤ ‖L‖ :=
      b.lowerBound w.val (hsubold w.property) s.val s.property
    have hv : ‖v‖ ≤ δ * ‖w.val‖ := by
      change ‖s.val • (χ w.val - b.1.B w.val)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans (herr w)
    have hback : ‖L‖ ≤ ‖L+v‖ + ‖v‖ := by
      have h := norm_sub_le (L+v) v
      rwa [add_sub_cancel_right] at h
    change (b.1.c/4)*‖w.val‖ ≤ ‖L+v‖
    dsimp only [δ] at hv
    rw [show (b.1.c/2)*‖w.val‖ = (b.1.c/4)*‖w.val‖ + (b.1.c/4)*‖w.val‖ by ring] at hL
    linarith

#print axioms actualDiagonalZeroBall_sameJetPairHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
