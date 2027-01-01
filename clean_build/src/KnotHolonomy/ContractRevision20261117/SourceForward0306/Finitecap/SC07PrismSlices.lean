import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PrismChartTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PullbackComposition
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01 ContinuousAlternatingMap
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)
local notation "Rt" => 𝓘(ℝ,ℝ)
local notation "IP" => I.prod Rt
variable [IsManifold I ∞ M]

theorem timeSlice_smooth (t : ℝ) :
    ContMDiff I IP ∞ (fun p : M => (p,t)) :=
  contMDiff_id.prodMk contMDiff_const

def timeSlicePullback (k : ℕ) (t : ℝ) :
    NativeSmooth (M := M × ℝ) IP k →ₗ[ℂ] NativeSmooth (M := M) I k :=
  nativeSmoothPullback IP I (timeSlice_smooth I t) k

theorem timeSlice_mfderiv (t : ℝ) (p : M) :
    (mfderiv I IP (fun q : M => (q,t)) p : E →L[ℝ] E × ℝ) = ContinuousLinearMap.inl ℝ E ℝ := by
  have hi : MDifferentiableAt I I (id : M → M) p := mdifferentiableAt_id
  have hc : MDifferentiableAt I Rt (fun _ : M => t) p := mdifferentiableAt_const
  have h := mfderiv_prodMk hi hc
  rw [mfderiv_id,mfderiv_const] at h
  exact h

theorem sliceCoordinate (k : ℕ) (t : ℝ) (A : NativeSmooth (M := M × ℝ) IP k)
    (p : M) (z : E) (hz : z ∈ (extChartAt I p).target) :
    nativeCoordinate I k (timeSlicePullback I k t A).val p z =
      restrictTime k (nativeCoordinate IP k A.val (p,0) (z,t)) := by
  let q := (extChartAt I p).symm z
  let L := basePrismChartLin I p z
  rw [timeCoordinate_raw I k A.val p z hz t]
  let R : TimeForms (X := E) k := A.val (q,t)
  let D : E →L[ℝ] E × ℝ := mfderiv I IP (fun q : M => (q,t)) q
  change (R.compContinuousLinearMap D).compContinuousLinearMap L =
    (R.compContinuousLinearMap (L.prodMap (ContinuousLinearMap.id ℝ ℝ))).compContinuousLinearMap
      (ContinuousLinearMap.inl ℝ E ℝ)
  rw [show D = ContinuousLinearMap.inl ℝ E ℝ from timeSlice_mfderiv I t q]
  rfl

#print axioms sliceCoordinate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
