import GP041076ActualCalibratedFrameV3
import Mathlib.LinearAlgebra.Dimension.Finrank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041077
open GP041073 GP041070 GP041071 GP041072 GP031055 GP031059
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
private theorem shearDet_one {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (b : Module.Basis (Fin 2) ℝ E) (c : Module.Basis (Fin 2) ℝ F) (a : Fin 2→E) :
    (b.prod c).det (Sum.elim (fun i=>(b i,0)) (fun i=>(a i,c i)))=1 := by
  let m : Matrix (Fin 2) (Fin 2) ℝ := fun i j=>b.repr (a j) i
  have H : (b.prod c).toMatrix (Sum.elim (fun i=>(b i,0)) (fun i=>(a i,c i))) =
      Matrix.fromBlocks 1 m 0 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [m,Module.Basis.toMatrix_apply,Module.Basis.prod_repr_inl,Module.Basis.prod_repr_inr,
        Matrix.fromBlocks,Matrix.one_apply,Finsupp.single_apply,eq_comm]
  rw [Module.Basis.det_apply,H,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
def ambientWithLifts (P : GP03Data x d n S hn D7) (y : OriginalSigma x d S.completion) (b : Module.Basis (Fin 2) ℝ V2) (h : Fin 2→V4) : Fin 4→V4 :=
  Sum.elim (fun i=>tangentNormalSplitting x d n S hn D7 P y (b i,0)) h ∘ (finSumFinEquiv (m := 2) (n := 2)).symm
theorem physicalLiftDet_one (P : GP03Data x d n S hn D7) (y : OriginalSigma x d S.completion) (b : Module.Basis (Fin 2) ℝ V2)
    (c : Module.Basis (Fin 2) ℝ (physicalNormalFiber x d n S y)) (h : Fin 2→V4) (hh : ∀ i,physicalNormalProjection x d n S y (h i)=c i) :
    (adaptedBasis x d n S hn D7 P y b c).det (ambientWithLifts x d n S hn D7 P y b h)=1 := by
  let L := tangentNormalSplitting x d n S hn D7 P y
  let a : Fin 2→V2 := fun i=>(L.symm (h i)).1
  have hr (i : Fin 2) : (L.symm (h i)).2 = c i := by
    have eq := normalProjection_splitting x d n S hn D7 P y (L.symm (h i)).1 (L.symm (h i)).2
    change physicalNormalProjection x d n S y (L (L.symm (h i))) = _ at eq
    rw [L.apply_symm_apply,hh] at eq; exact eq.symm
  rw [adaptedBasis,Module.Basis.det_reindex,Module.Basis.det_map]
  apply Eq.trans _ (shearDet_one b c a)
  congr 1
  funext i
  rcases i with i|i
  · simp [ambientWithLifts,Function.comp_def]
  · simp only [ambientWithLifts,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
    exact Prod.ext rfl (hr i)
#print axioms physicalLiftDet_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041077
