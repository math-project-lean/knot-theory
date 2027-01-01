import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07CoefficientBounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open Filter MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
open NativeEuclideanL2
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)

def nativeCoefficientSlotDecoder (q : ℕ) (i : A.Chart) (k : Fin q → Fin A.dimension) :
    NativeE 3 →L[ℝ] NativeAlternating A.dimension q (V i) := by
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  exact (alternatingCoefficientDecoder A.dimension q (V i)).comp
    ((ContinuousLinearMap.single ℝ (fun _ : Fin q → Fin A.dimension => V i) k).comp
      (Geometry.GG37.nativeColour A V B i).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Actual finite sum of decoded coefficient L2 classes. This uses the SAME
alternating fibre, but its coordinate operator norm is not identified with the
original weighted geometric H^m norm. -/
def nativeDecodedL2 (q : ℕ) (i : A.Chart)
    (u : (Fin q → Fin A.dimension) → ChartL2 A.dimension 3) :
    Lp (NativeAlternating A.dimension q (V i)) 2 (volume : Measure A.Model) :=
  ∑ k, (nativeCoefficientSlotDecoder A V B q i k).compLpL 2 volume (u k)

def nativeDecodedL2Approximation (q : ℕ) (i : A.Chart) (margin : ℝ) (hm : 0 < margin)
    (u : (Fin q → Fin A.dimension) → ChartL2 A.dimension 3) (n : ℕ) :
    Lp (NativeAlternating A.dimension q (V i)) 2 (volume : Measure A.Model) :=
  nativeDecodedL2 A V B q i (fun k => l2Mollify A.dimension 3
    (NativeMollifierApproximation.approximationRadius margin n)
    (NativeMollifierApproximation.approximationRadius_pos margin hm n) (u k))

theorem nativeDecodedL2Approximation_tendsto (q : ℕ) (i : A.Chart) (margin : ℝ) (hm : 0 < margin)
    (u : (Fin q → Fin A.dimension) → ChartL2 A.dimension 3) :
    Tendsto (nativeDecodedL2Approximation A V B q i margin hm u) atTop
      (𝓝 (nativeDecodedL2 A V B q i u)) := by
  unfold nativeDecodedL2Approximation nativeDecodedL2
  apply tendsto_finset_sum
  intro k _
  exact ((nativeCoefficientSlotDecoder A V B q i k).compLpL 2 volume).continuous.tendsto _ |>.comp
    (l2Mollify_tendsto A.dimension 3 margin hm (u k))

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeCoefficientSlotDecoder
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeDecodedL2Approximation_tendsto
