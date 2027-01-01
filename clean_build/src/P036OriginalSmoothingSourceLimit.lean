import P036OriginalSmoothingProjection
import P036OriginalTargetDensityInvariants

/-! The limit of the actual compact averaging/projection chain is the same
original genuine self-dual native core. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalSmoothingSourceLimit
open NativeInvariantSmoothing P036OriginalSmoothingProjection
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (Ra : NativeAlternatingTensorData A V B 2)
  (H : NativeHodgeTwoData A V)
  (s : ActualNativeCores.SelfDual A V B Ra H)
  (i : A.Chart) (K : Set A.Model)
  (hs : s.val ∈ NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)

/-- The same source, regarded in its actual compact chart stage. -/
def sourceStage : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K :=
  ⟨s.val, hs⟩

include hs

theorem cutoff_fixes_source (rho : A.Model → ℝ)
    (hrho : ∀ x ∈ K, rho x = 1) :
    (fun x => rho x • s.val.val i x) = s.val.val i := by
  funext x
  by_cases hx : x ∈ K
  · rw [hrho x hx, one_smul]
  · rw [hs.1 x hx, smul_zero]

/-- This is the limiting function of the very same compact-cutoff,
finite-deck-average, genuine-Hodge-projection operation used for the new
approximants; the operation fixes the original source on the full chart. -/
theorem genuine_chain_limit_same_source (rho : A.Model → ℝ)
    (hrho : ∀ x ∈ K, rho x = 1) :
    nativeGenuineTensorAverageZero A V B H Ra i
      (fun x => rho x • s.val.val i x) = s.val.val i := by
  rw [cutoff_fixes_source A V B Ra H s i K hs rho hrho]
  exact P036OriginalTargetDensity.genuineAverageZero_fixes_full_core A V B Ra H s i

/-- Summing the generated genuine-projector coefficient blocks produces
exactly the same original colour contraction at the limit. -/
theorem projection_matrix_limit_same_source
    (hKU : K ⊆ A.domain i) (rho : A.Model → ℝ)
    (hrho : ∀ x ∈ K, rho x = 1)
    (w : Fin 2 → A.Model) (x : A.Model) :
    (∑ k : Fin 2 → Fin A.dimension,
      compactProjectionBlock A V B H i k w rho x
        (Geometry.GG37.nativeColour A V B i
          (s.val.val i x (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (k j))))) =
      alternatingColourReadout A V B i w (s.val.val i x) := by
  classical
  by_cases hx : x ∈ K
  · simp only [compactProjectionBlock, if_pos (hKU hx), hrho x hx, one_smul]
    rw [genuineProjectionBlock_sum]
    unfold nativeSelfDualProjection
    rw [s.property i x (hKU hx), ← two_smul ℝ (s.val.val i x), smul_smul]
    norm_num
  · rw [hs.1 x hx]
    change (∑ k : Fin 2 → Fin A.dimension,
      compactProjectionBlock A V B H i k w rho x
        (Geometry.GG37.nativeColour A V B i 0)) =
      alternatingColourReadout A V B i w 0
    simp only [map_zero, Finset.sum_const_zero]

#print axioms genuine_chain_limit_same_source
#print axioms projection_matrix_limit_same_source
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalSmoothingSourceLimit
