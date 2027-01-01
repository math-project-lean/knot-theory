import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01CompactOpenEndpoints
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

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
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance : CompactSpace X := (actualGP02 x d n S).compact
local instance : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)












open GC03 GC04 Filter
open scoped Topology

/-- The literal 2+2 differential candidate in the original surface chart:
the true tangent derivative plus the true GC02-orthogonal GP04 lift. -/
def actualNormalExpFullZeroBlock
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma) :
    (V2 × V2) →L[ℝ] Coord 4 :=
  (actualNormalExpChartEncoding.symm.toContinuousLinearMap.comp
    (actualChartTangent x d n S hn D7 P i y)).coprod
      (actualNormalExpChartVelocity x d n S hn D7 P g D5 i y)

theorem actualNormalExpFullZeroBlock_apply
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma) (u w : V2) :
    actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y (u,w) =
      actualNormalExpChartEncoding.symm (actualChartTangent x d n S hn D7 P i y u) +
        actualNormalExpChartVelocity x d n S hn D7 P g D5 i y w := rfl

/-- Zero kernel using only the actual transported tangent range and the
original physical quotient section. -/
theorem actualNormalExpFullZeroBlock_injective
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    Injective (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y) := by
  let T := actualChartTangent x d n S hn D7 P i y
  let R := actualAmbientChange x d n S i.1 y
  let e := actualNormalExpChartEncoding
  let C := positiveFrameCover x d n S hn D7 P
  let Q := actualQuotientAt x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5) y
  let O := actualAuxiliaryOrthogonalLift x d n S hn D7 P g D5 y
  let Rep := actualOrthogonalRepresentative x d n S hn D7 P g D5 y
  let B := actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y
  have hsrc := (actualFrameCover x d n S hn D7 P).signedSource_subset
    (actualNormalForm x d n S hn D7 P) i.1 i.2 hy
  have hR := actualAmbientChange_invertible x d n S hn D7 P i.1 y hsrc.1.2
  have hTR := actualChartTangent_exact_range x d n S hn D7 P i y hy
  have hk (z : V2 × V2) (hz : B z = 0) : z = 0 := by
    let q := (C.frame i y).symm z.2
    have hz' : e.symm (T z.1) + e.symm (R (Rep q)) = 0 := hz
    rw [← map_add] at hz'
    have hh : T z.1 + R (Rep q) = 0 :=
      e.symm.injective (hz'.trans e.symm.map_zero.symm)
    have hmem : T z.1 ∈ (tangentPlaneAt x d n S y).map R.toLinearMap := by
      rw [hTR]
      exact ⟨z.1,rfl⟩
    obtain ⟨t,ht,hRt⟩ := hmem
    change R t = T z.1 at hRt
    have hv : t + Rep q = 0 := by
      apply hR.injective
      rw [R.map_add, R.map_zero, hRt]
      exact hh
    have htq : Q t = 0 := by
      apply LinearMap.mem_ker.mp
      change t ∈ (actualQuotientAt x d n S hn D7 P (GP04.actual x d n S hn D7 P g D5) y).ker
      rw [O.kernel_exact]
      exact ht
    have hq : Q (Rep q) = q :=
      actualOrthogonalRepresentative_section x d n S hn D7 P g D5 y q
    have hq0 : q = 0 := by
      have h := congrArg Q hv
      simpa only [map_add, htq, hq, zero_add, map_zero] using h
    have hw0 : z.2 = 0 := (C.frame i y).symm.injective
      (hq0.trans (C.frame i y).symm.map_zero.symm)
    have hu0 : z.1 = 0 := by
      apply actualChartTangent_injective x d n S hn D7 P i y hy
      change T z.1 = T 0
      rw [T.map_zero]
      have harg : q = 0 := hq0
      rw [harg, Rep.map_zero, R.map_zero, add_zero] at hh
      exact hh
    exact Prod.ext hu0 hw0
  intro z z' hzz
  have hz : B (z-z') = 0 := by
    rw [B.map_sub,show B z = B z' from hzz,sub_self]
  exact sub_eq_zero.mp (hk _ hz)

/-- The exact beta derivative candidate is a continuous-linear equivalence,
not a new or enlarged imported normal block. -/
def actualNormalExpFullZeroBlockEquiv
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    (V2 × V2) ≃L[ℝ] Coord 4 := by
  let B := actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y
  let D : (V2 × V2) ≃L[ℝ] Coord 4 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, GC03.Coord, Module.finrank_pi])
  let J := D.symm.toLinearEquiv.toLinearMap.comp B.toLinearMap
  have hJ : Injective J :=
    D.symm.injective.comp (actualNormalExpFullZeroBlock_injective x d n S hn D7 P g D5 i y hy)
  exact (LinearEquiv.ofInjectiveEndo J hJ).toContinuousLinearEquiv.trans D

theorem actualNormalExpFullZeroBlockEquiv_exact
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    (actualNormalExpFullZeroBlockEquiv x d n S hn D7 P g D5 i y hy).toContinuousLinearMap =
      actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y := by
  let D : (V2 × V2) ≃L[ℝ] Coord 4 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, GC03.Coord, Module.finrank_pi])
  apply ContinuousLinearMap.ext
  intro z
  change D (D.symm (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y z)) = _
  exact D.apply_symm_apply _

theorem actualNormalExpFullZeroBlock_bijective
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    Bijective (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y) := by
  rw [← actualNormalExpFullZeroBlockEquiv_exact x d n S hn D7 P g D5 i y hy]
  exact (actualNormalExpFullZeroBlockEquiv x d n S hn D7 P g D5 i y hy).bijective

#print axioms actualNormalExpFullZeroBlock
#print axioms actualNormalExpFullZeroBlock_injective
#print axioms actualNormalExpFullZeroBlockEquiv
#print axioms actualNormalExpFullZeroBlockEquiv_exact
#print axioms actualNormalExpFullZeroBlock_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
