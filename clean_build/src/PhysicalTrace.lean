import TailEntry
import ReverseCore
import ChartGradient
import CalibratedInverse
import MetricSymbol
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import OriginalTargetTail
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import CylinderTravelEscape
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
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
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.P036OriginalDifferentialPhysical
open KnotHolonomy.P036OriginalNativePhysicalCore KnotHolonomy.P036OriginalAllJets
open NativeFiniteJets NativePositiveWeights KnotHolonomy.P002I02

theorem physical_frame_trace {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model m) M]
    [IsManifold (𝓡 m) ∞ M] {V : M → Type*}
    [∀ z : M, NormedAddCommGroup (V z)] [∀ z : M, InnerProductSpace ℝ (V z)]
    (g : SmoothMetric M) (B : CovariantSobolev.Tensor (V:=V) 2)
    (q : M) (e : Fin m → TangentSpace (𝓡 m) q)
    (he : ∀ i j, g.tensor q (e i) (e j) = if i=j then 1 else 0) :
    nativeTensorTraceLast g B q Fin.elim0 = ∑ i, B q ![e i, e i] := by
  have hi : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a ha j
    have H : g.tensor q (e j) (∑ i, a i • e i) = 0 := by rw [ha,map_zero]
    simpa [map_sum,map_smul,he] using H
  have hcard : Fintype.card (Fin m) = Module.finrank ℝ (TangentSpace (𝓡 m) q) := by
    change Fintype.card (Fin m) = Module.finrank ℝ (EuclideanSpace ℝ (Fin m))
    simp
  let b := basisOfLinearIndependentOfCardEqFinrank' e hi hcard
  have hb (i : Fin m) : b i = e i := by exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' e hi hcard) i
  have hg : LinearMap.BilinForm.toMatrix b (actualMetricBilinear g q) = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hb, hb, Matrix.one_apply]
    exact he i j
  rw [nativeTensorTraceLast_in_basis g B q b Fin.elim0, hg, inv_one]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq,one_smul,hb]
    apply congrArg (B q)
    funext j
    fin_cases j <;> rfl
  · intro j _ hji
    rw [Matrix.one_apply_ne hji.symm,zero_smul]
  · simp

universe u
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {ω₁ : ℝ}
  (S : ASDSetup.Raw.{u} d ν ω₁)

theorem weighted_first_jet (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
    (w : BaseWeight (originalNativeAtlas S)) (s : OriginalCore S 1 R) :
    (jet S ⟨physicalTensor S R (weightedInput S R w s),
      physicalTensor_smooth S R (weightedInput S R w s)⟩ 1).val =
      weightedFirst S R w s := by
  rw [jet_succ,jet_zero]
  rfl

#print axioms physical_frame_trace
#print axioms weighted_first_jet
end Knot036.Cutoff
end
