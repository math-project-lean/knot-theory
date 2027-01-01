import KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P043OriginalProductCores
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalActualChannels
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037IncomingSourceOrientation
import P037OriginalCalibratedCopyData
import P037OutgoingSourceOrientation
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053E29OriginalLocalCore
import P053E29OriginalRestrictedCore
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex
import K036ForwardSource
import P043RotationWholeTargetMapsTail
import P053N12OriginalCoreDefect
import FullEndStar
import PhysicalTrace
import OriginalPhysicalProjection
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 9200
set_option maxHeartbeats 1710000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeTensorTraceLast
open NativeMetricCoordinates NativeTensorTraceCoordinates NativeWeakCurvatureConstruction
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.P036OriginalDifferentialPhysical
open KnotHolonomy.P036OriginalNativePhysicalCore KnotHolonomy.P036OriginalAllJets
open NativeFiniteJets NativePositiveWeights KnotHolonomy.P002I02

universe u
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₁ : ℝ}
  (S : ASDSetup.Raw.{u} d ν ω₁)

open KnotHolonomy.P036OriginalNativeHodgeData NativeInvariantSmoothing
open KnotHolonomy.P036OriginalDifferentialCore

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (i : A.Chart) (z : A.Model)
  (q : Complement S.completion)
  (T : A.Model →L[ℝ] TangentSpace (𝓡 4) q)
  (J : Fiber S.bundle q ≃ₗᵢ[ℝ] V i)
local notation "Two" => TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] Fiber S.bundle q
local notation "Alt" => NativeAlternating A.dimension 2 (V i)
local notation "Ordered" => NativeOrdered A.dimension 2 (V i)

def StarRead : Prop :=
    ∀ (B : Two) (a : Alt), (∀ v, a v = J (B (fun k => T (v k)))) →
      ∀ v, H.star i z a v = J (hodgeAt S.completion S.metricData.metric q B (fun k => T (v k)))

theorem trace_on_regular
    (hz : z ∈ A.domain i) (e : Fin 4 ≃ Fin A.dimension)
    (hg : ∀ v w, g.tensor i z v w = S.metricData.metric.tensor q (T v) (T w))
    (B : CovariantTensor S.bundle 2) (R : Ordered)
    (hr : ∀ v, R v = J (B q (fun k => T (v k)))) :
    metricTrace g i z R = J (nativeTensorTraceLast S.metricData.metric B q Fin.elim0) := by
  let f := Geometry.GG37.nativeMetricFrame A g i z
  let b : Fin 4 → TangentSpace (𝓡 4) q := fun j => T (f (e j))
  have hb (j k : Fin 4) : S.metricData.metric.tensor q (b j) (b k) = if j=k then 1 else 0 := by
    simp only [b,← hg,f,Geometry.GG37.nativeMetricFrame_orthonormal A g i z hz,
      EmbeddingLike.apply_eq_iff_eq]
  rw [physical_frame_trace S.metricData.metric B q b hb,map_sum]
  change (∑ j, R (fun _ => f j)) = _
  symm
  apply Fintype.sum_equiv e
  intro j
  rw [hr]
  have he : (fun _ : Fin 2 => T (f (e j))) = ![b j,b j] := by
    funext k; fin_cases k <;> rfl
  rw [he]

theorem exterior_on_regular
    (B : CovariantTensor S.bundle 2) (R : Ordered)
    (hr : ∀ v, R v = J (B q (fun k => T (v k))))
    (v : Fin 2 → A.Model) :
    realAlternationLinear A.dimension 2 (V i) R v =
      J (nativeTensorExteriorOutput S.bundle B q (fun k => T (v k))) := by
  have hv : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,realAlternationLinear_two,hr,hr,← map_sub]
  have h (a b : A.Model) : (fun k : Fin 2 => T (![a,b] k)) = ![T a,T b] := by
    funext j; fin_cases j <;> rfl
  rw [h,h]
  exact congrArg J (antisymmetricDerivative_apply (S.bundle.Fiber q) (B q) _ _).symm

theorem sd_on_regular
    (hs : StarRead S H i z q T J)
    (B : CovariantTensor S.bundle 2) (R : Ordered)
    (hr : ∀ v, R v = J (B q (fun k => T (v k))))
    (v : Fin 2 → A.Model) :
    nativeSelfDualProjection A V H i z (realAlternationLinear A.dimension 2 (V i) R) v =
      J (nativeTensorSelfDualOutput S.bundle S.metricData.metric B q (fun k => T (v k))) := by
  let B' := nativeTensorExteriorOutput S.bundle B q
  let W := realAlternationLinear A.dimension 2 (V i) R
  let a := fun k => T (v k)
  have hread : ∀ u, W u = J (B' (fun k => T (u k))) := exterior_on_regular S i q T J B R hr
  have hsd : H.star i z W v = J (hodgeAt S.completion S.metricData.metric q B' a) :=
    hs B' W hread v
  change (1/2:ℝ) • (W v + H.star i z W v) =
    J ((1/2:ℝ) • (B' a + hodgeAt S.completion S.metricData.metric q B' a))
  rw [hread,hsd,map_smul,map_add]

local notation "ω₀" => BaseWeight (originalNativeAtlas S)
theorem physically_projected
    (hz : z ∈ A.domain i) (e : Fin 4 ≃ Fin A.dimension)
    (hg : ∀ v w, g.tensor i z v w = S.metricData.metric.tensor q (T v) (T w))
    (hs : StarRead S H i z q T J) (hS : S.GeometryConditions)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 0)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (w : ω₀) (s : OriginalCore S 1 R1)
    (R : Ordered)
    (hr : ∀ v, R v = J (weightedFirst S R1 w s q (fun k => T (v k)))) :
    let t := Knot036.Atlas.runLinear (operatorCore S hS R0 R1 R2 Ra w) s
    let B := project g H i z ((w.val q.val)⁻¹ • R)
    B.1 = J (physicalTensor S R0 t.1 q Fin.elim0) ∧
      ∀ v, B.2 v = J (physicalTensor S R2 (NativeTargetJets.alternatingCoreToOrdered Ra R2 t.2.val)
        q (fun k => T (v k))) := by
  have h := original_projected_physical S hS R0 R1 R2 Ra w s
  let c := (w.val q.val)⁻¹
  let B := weightedFirst S R1 w s
  dsimp only
  rw [h.1,h.2,map_smul]
  constructor
  · change c • (-metricTrace g i z R) =
      J (-(c • nativeTensorTraceLast S.metricData.metric B q Fin.elim0))
    rw [trace_on_regular S g i z q T J hz e hg B R hr,map_neg,map_smul,smul_neg]
  · intro v
    change c • Real.sqrt 2 • nativeSelfDualProjection A V H i z
        (realAlternationLinear A.dimension 2 (V i) R) v =
      J (Real.sqrt 2 • c • nativeTensorSelfDualOutput S.bundle S.metricData.metric B q (fun k => T (v k)))
    rw [sd_on_regular S H i z q T J hs B R hr,map_smul,map_smul,smul_comm c]

#print axioms StarRead
#print axioms trace_on_regular
#print axioms exterior_on_regular
#print axioms sd_on_regular
#print axioms physically_projected
end Knot036.Cutoff
end
