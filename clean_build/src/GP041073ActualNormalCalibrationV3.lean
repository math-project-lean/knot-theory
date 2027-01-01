import GP041070AlgebraicSplittingV3
import GP041072ActualConsumerV3
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041073
open GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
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

open GP031067Consumer
def adaptedBasis (P : GP03Data x d n S hn D7) (y : OriginalSigma x d S.completion)
    (b : Module.Basis (Fin 2) ℝ V2) (c : Module.Basis (Fin 2) ℝ (physicalNormalFiber x d n S y)) :
    Module.Basis (Fin 4) ℝ V4 :=
  (((b.prod c).map (tangentNormalSplitting x d n S hn D7 P y)).reindex finSumFinEquiv)
private theorem topAtBasis_ne_zero {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin k) ℝ E) (A : E [⋀^Fin k]→L[ℝ] ℝ) (ha : A≠0) : A b≠0 := by
  intro hz
  have eq := A.toAlternatingMap.eq_smul_basis_det b
  change A.toAlternatingMap b = 0 at hz
  rw [hz,zero_smul] at eq
  exact ha (ContinuousAlternatingMap.toAlternatingMap_injective eq)

theorem same_P_actual_normal_calibration (P : GP03Data x d n S hn D7) :
    ∃ (OS : SmoothOrientation (n:=2) (OriginalSigma x d S.completion))
      (OX : SmoothOrientation (n:=4) (ActualTwoCapAttachment x d S.completion)),
      (∀ z w,0<OS.topForm z w ↔ actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) z w) ∧
      (∀ z w,0<OX.topForm z w ↔ positiveQuotientFrame x d S.completion z w) ∧
      ∀y : OriginalSigma x d S.completion,∀b : Module.Basis (Fin 2) ℝ V2,
      ∀c : Module.Basis (Fin 2) ℝ (physicalNormalFiber x d n S y),
      ∃ A : (physicalNormalFiber x d n S y) [⋀^Fin 2]→ₗ[ℝ] ℝ,A≠0 ∧
        OS.topForm y b * A c = OX.topForm y.val (adaptedBasis x d n S hn D7 P y b c) := by
  obtain ⟨os,hs,_⟩ := P.positiveOrientation
  obtain ⟨ox,hx⟩ := same_original_smooth_ambient_orientation x d n S
  refine ⟨os,ox,hs,hx,?_⟩
  intro y b c
  let t := os.topForm y b
  let v := ox.topForm y.val (adaptedBasis x d n S hn D7 P y b c)
  have ht : t≠0 := topAtBasis_ne_zero b _ (os.nonvanishing y)
  have hv : v≠0 := topAtBasis_ne_zero (adaptedBasis x d n S hn D7 P y b c) _ (ox.nonvanishing y.val)
  let A := (v/t) • c.det
  have eq : A c=v/t := by simp [A,AlternatingMap.smul_apply,smul_eq_mul,Module.Basis.det_self]
  refine ⟨A,?_,?_⟩
  · intro hz
    have h := congrArg (fun f : (physicalNormalFiber x d n S y) [⋀^Fin 2]→ₗ[ℝ] ℝ=>f c) hz
    exact div_ne_zero hv ht (eq.symm.trans h)
  · change t*A c=v; rw [eq]; field_simp
#print axioms same_P_actual_normal_calibration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041073
