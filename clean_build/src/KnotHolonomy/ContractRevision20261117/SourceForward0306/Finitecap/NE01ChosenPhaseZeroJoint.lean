import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01FullZeroBlock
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

/-- Recover the full derivative from the two partial derivatives when the
joint derivative is already known to exist. Only used for literal actual
chosen-flow endpoint maps below and in the actual local inverse. -/
theorem fullFDerivAt_of_partials {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {p : E} {v : F}
    {A : E →L[ℝ] G} {B : F →L[ℝ] G}
    (h : DifferentiableAt ℝ f (p,v))
    (ha : HasFDerivAt (fun q => f (q,v)) A p)
    (hb : HasFDerivAt (fun w => f (p,w)) B v) :
    HasFDerivAt f (A.coprod B) (p,v) := by
  let D := fderiv ℝ f (p,v)
  let L := ContinuousLinearMap.inl ℝ E F
  let R := ContinuousLinearMap.inr ℝ E F
  have hD : HasFDerivAt f D (p,v) := h.hasFDerivAt
  have hLA : D.comp L = A :=
    (hD.comp p (hasFDerivAt_prodMk_left p v)).unique ha
  have hRB : D.comp R = B :=
    (hD.comp v (hasFDerivAt_prodMk_right p v)).unique hb
  have hmap : D = A.coprod B := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,w⟩
    have h1 : D (u,0) = A u := DFunLike.congr_fun hLA u
    have h2 : D (0,w) = B w := DFunLike.congr_fun hRB w
    have hs : (u,w) = (u,0) + (0,w) := by simp
    calc
      D (u,w) = D ((u,0)+(0,w)) := congrArg D hs
      _ = A u + B w := by rw [D.map_add,h1,h2]
      _ = (A.coprod B) (u,w) := rfl
  exact hmap ▸ hD

/-- Joint C∞ and joint first derivative of the same actual chosen compact
flow endpoint map at any interior ambient base point of that compact set.
Neither the 0-section nor the base derivative is added as an assumption:
the GC04.zero law is used in an honest open neighborhood of the base. -/
theorem actualNormalExpChosenPhaseZeroJointJet (a : X) (K : Set (Coord 4))
    (hK : IsCompact K) (hU : K ⊆ actualNormalExpNativeChartTarget x d n S a)
    (p : Coord 4) (hp : p ∈ interior K) :
    let A := actualNormalExpChosenDataOn x d n S g a K hK hU
    let Φ := fun z : Coord 4 × Coord 4 => normalizedExp A z.1 (A.time/2) z.2
    ContDiffAt ℝ ∞ Φ (p,0) ∧ Φ (p,0) = p ∧
      HasFDerivAt Φ ((ContinuousLinearMap.id ℝ (Coord 4)).coprod
        (ContinuousLinearMap.id ℝ (Coord 4))) (p,0) := by
  intro A Φ
  let A4 : GC04Data A := actualNormalExpChosenGC04On x d n S g a K hK hU
  let T := A.time/2
  let Z : (Coord 4 × Coord 4) → Phase 4 × ℝ :=
    fun z => ((z.1,T⁻¹ • z.2),T)
  let P : Set (Phase 4 × ℝ) := Metric.thickening A.radius (phaseZero K) ×ˢ Ioo (-A.time) A.time
  have hT : 0 < T := half_pos A.time_pos
  have hZ : ContDiff ℝ ∞ Z := by
    unfold Z
    fun_prop
  have hphase : (p, (0 : Coord 4)) ∈ Metric.thickening A.radius (phaseZero K) :=
    Metric.self_subset_thickening A.radius_pos _ ⟨p,interior_subset hp,rfl⟩
  have hz : Z (p,0) ∈ P := by
    change (p,T⁻¹ • (0 : Coord 4)) ∈ Metric.thickening A.radius (phaseZero K) ∧ T ∈ Ioo (-A.time) A.time
    rw [smul_zero]
    exact ⟨hphase,by constructor <;> dsimp [T] <;> linarith [A.time_pos]⟩
  have hP : IsOpen P := Metric.isOpen_thickening.prod isOpen_Ioo
  have hf0 : ContDiffAt ℝ ∞ (fun t : Phase 4 × ℝ => (A.flow t.1 t.2).1) (Z (p,0)) :=
    (A4.joint_smooth.fst _ hz).contDiffAt (hP.mem_nhds hz)
  have hf : ContDiffAt ℝ ∞ Φ (p,0) := hf0.comp (p,0) hZ.contDiffAt
  let I := ContinuousLinearMap.id ℝ (Coord 4)
  have ha : HasFDerivAt (fun q => Φ (q,0)) I p := by
    have heq : (fun q : Coord 4 => Φ (q,0)) =ᶠ[𝓝 p] (fun q => q) := by
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq
      exact A4.zero q (interior_subset hq)
    exact (hasFDerivAt_id p).congr_of_eventuallyEq heq
  have hb : HasFDerivAt (fun w => Φ (p,w)) I 0 := A4.velocity p (interior_subset hp)
  exact ⟨hf,A4.zero p (interior_subset hp),
    fullFDerivAt_of_partials (hf.differentiableAt (by simp)) ha hb⟩

#print axioms actualNormalExpChosenPhaseZeroJointJet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
