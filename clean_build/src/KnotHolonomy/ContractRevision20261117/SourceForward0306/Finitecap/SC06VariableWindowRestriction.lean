import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06OriginalPositivePhysicalGerms
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualCochainMapsV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01 SC01 SC05 SC07 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Bc" => actualBoundary x d n hn
local notation "Mi" => ↥(capInteriorOpen x d n hn)
local notation "Jb" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "Jw" => (Jb).prod 𝓘(ℝ,ℝ)
local notation "JM" => 𝓘(ℝ,E4)
local notation "O" => OmegaO x d n hn
variable (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time)
abbrev windowForms (r : ℝ) (k : ℕ) :=
  letI := actualBoundaryChartedSpace x d n hn
  NativeSmooth (M:=Bc × positiveWindow r) Jw k
def windowD (r : ℝ) (k : ℕ) : windowForms x d n hn r k →ₗ[ℂ] windowForms x d n hn r (k+1) := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeD Jw k
def windowRestrict (k : ℕ) : O k →ₗ[ℂ] windowForms x d n hn r k := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact (nativeSmoothPullback JM Jw (windowM_smooth x d n hn A hr) k).comp (fromRetainedOrdinary x d n hn k)
theorem windowRestrict_chain (k : ℕ) :
    (windowD x d n hn r k).comp (windowRestrict x d n hn A hr k) =
      (windowRestrict x d n hn A hr (k+1)).comp (dOrdinary x d n hn k) := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let P := nativeSmoothPullback JM Jw (windowM_smooth x d n hn A hr)
  change (nativeD Jw k).comp ((P k).comp _) = ((P (k+1)).comp _).comp _
  rw [← LinearMap.comp_assoc,nativeD_pullback JM Jw (windowM_smooth x d n hn A hr), LinearMap.comp_assoc,
    show (nativeD JM k).comp (fromRetainedOrdinary x d n hn k) = _ from fromRetained_chain x d n hn k]
  rfl
theorem quotient_eq_restrict_on_some_window (k : ℕ) (a b : O k)
    (h : piR x d n hn k a = piR x d n hn k b) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ hδ : δ < A.time,
      windowRestrict x d n hn A hδ.le k a = windowRestrict x d n hn A hδ.le k b := by
  obtain ⟨δ,hδ,hA,hh⟩ := (quotient_eq_iff_original_positive_window x d n hn A k a b).mp h
  refine ⟨δ,hδ,hA,Subtype.ext ?_⟩
  funext z
  letI := actualBoundaryChartedSpace x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact congrArg (fun w : TangentSpace JM (windowM x d n hn A hA.le z) [⋀^Fin k]→L[ℝ] ℂ => w.compContinuousLinearMap (mfderiv Jw JM (windowM x d n hn A hA.le) z)) (hh z)
#print axioms windowRestrict_chain
#print axioms quotient_eq_restrict_on_some_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
