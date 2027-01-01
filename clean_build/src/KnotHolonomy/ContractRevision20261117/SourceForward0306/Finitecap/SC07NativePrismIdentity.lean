import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PrismGerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PrismSlices
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PrismSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07NativePrismWithin
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07NativePrismZeroWithin
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold MeasureTheory Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01 ContinuousAlternatingMap
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "IP" => I.prod 𝓘(ℝ,ℝ)

theorem nativeCoordinate_sub_prism (k : ℕ) (a b : PointForms (M := M) I k) (p : M) :
    nativeCoordinate I k (a-b) p = nativeCoordinate I k a p - nativeCoordinate I k b p := rfl

theorem nativePrism_signed (hc : Convex ℝ (range I)) (hclosed : IsClosed (range I))
    (k : ℕ) (A : NativeSmooth (M := M × ℝ) IP (k+1)) :
    nativeD I k (nativePrism I hc hclosed k A) +
       nativePrism I hc hclosed (k+1) (nativeD IP (k+1) A) =
       timeSlicePullback I (k+1) 1 A - timeSlicePullback I (k+1) 0 A := by
  apply Subtype.ext
  funext p
  let z := extChartAt I p p
  let T := (extChartAt I p).target
  have hz : z ∈ T := (extChartAt I p).map_source (mem_extChartAt_source p)
  obtain ⟨S,hST,hzS,hS,hSC,hSU,hSN⟩ := compactConvexChartGerm I hc hclosed p z hz
  let W := nativeCoordinate IP (k+1) A.val (p,0)
  have hA : ContDiffOn ℝ ∞ W (subSlab S) :=
    (A.property (p,0)).mono (by rw [timeChart_target I p]; exact prod_mono hST Subset.rfl)
  have hDK : nativeCoordinate I (k+1) (nativeD I k (nativePrism I hc hclosed k A)).val p z =
      extDerivWithin (prismK k W) S z := by
    rw [show (nativeD I k (nativePrism I hc hclosed k A)).val =
        nativeRawD I k (nativePrism I hc hclosed k A).val from rfl,
      nativeCoordinate_nativeRawD I k _ p z hz]
    rw [← extDerivWithin_restrict hST (hSU z hzS) k _ 
      (((nativePrism I hc hclosed k A).property p).differentiableOn (by simp) z hz)]
    exact extDerivWithin_congr' (fun u hu => nativePrism_coordinate I k A p u (hST hu)) hzS
  have hKD : nativeCoordinate I (k+1) (nativePrism I hc hclosed (k+1) (nativeD IP (k+1) A)).val p z =
      prismK (k+1) (extDerivWithin W (subSlab S)) z := by
    rw [show (nativePrism I hc hclosed (k+1) (nativeD IP (k+1) A)).val =
      nativeRawPrism I (k+1) (nativeD IP (k+1) A).val from rfl,
      nativePrism_coordinate I _ _ p z hz]
    unfold prismK
    apply intervalIntegral.integral_congr
    intro t _
    exact congrArg (contractTime (k+1)) (timeCoordinate_nativeD_germ I p hST hSU (k+1) A hzS t)
  have hEq := prismK_within_signed hS hSC hSU k W hA hzS
  rw [← hDK, ← hKD, ← sliceCoordinate I (k+1) 1 A p z hz,
    ← sliceCoordinate I (k+1) 0 A p z hz] at hEq
  apply nativeCoordinate_center_injective I (k+1) p
  change nativeCoordinate I (k+1)
      ((nativeD I k (nativePrism I hc hclosed k A)).val +
       (nativePrism I hc hclosed (k+1) (nativeD IP (k+1) A)).val) p z =
    nativeCoordinate I (k+1) ((timeSlicePullback I (k+1) 1 A).val -
      (timeSlicePullback I (k+1) 0 A).val) p z
  rw [nativeCoordinate_add, Pi.add_apply, nativeCoordinate_sub_prism, Pi.sub_apply]
  exact hEq


theorem nativePrism_signed_zero (hc : Convex ℝ (range I)) (hclosed : IsClosed (range I))
    (A : NativeSmooth (M := M × ℝ) IP 0) :
    nativePrism I hc hclosed 0 (nativeD IP 0 A) =
       timeSlicePullback I 0 1 A - timeSlicePullback I 0 0 A := by
  apply Subtype.ext
  funext p
  let z := extChartAt I p p
  let T := (extChartAt I p).target
  have hz : z ∈ T := (extChartAt I p).map_source (mem_extChartAt_source p)
  obtain ⟨S,hST,hzS,hS,hSC,hSU,hSN⟩ := compactConvexChartGerm I hc hclosed p z hz
  let W := nativeCoordinate IP 0 A.val (p,0)
  have hA : ContDiffOn ℝ ∞ W (subSlab S) :=
    (A.property (p,0)).mono (by rw [timeChart_target I p]; exact prod_mono hST Subset.rfl)
  have hKD : nativeCoordinate I 0 (nativePrism I hc hclosed 0 (nativeD IP 0 A)).val p z =
      prismK 0 (extDerivWithin W (subSlab S)) z := by
    rw [show (nativePrism I hc hclosed 0 (nativeD IP 0 A)).val =
      nativeRawPrism I 0 (nativeD IP 0 A).val from rfl,
      nativePrism_coordinate I _ _ p z hz]
    unfold prismK
    apply intervalIntegral.integral_congr
    intro t _
    exact congrArg (contractTime 0) (timeCoordinate_nativeD_germ I p hST hSU 0 A hzS t)
  have hEq := prismK_within_signed_zero hSU W hA hzS
  rw [← hKD, ← sliceCoordinate I 0 1 A p z hz,
    ← sliceCoordinate I 0 0 A p z hz] at hEq
  apply nativeCoordinate_center_injective I 0 p
  change nativeCoordinate I 0 (nativePrism I hc hclosed 0 (nativeD IP 0 A)).val p z =
    nativeCoordinate I 0 ((timeSlicePullback I 0 1 A).val - (timeSlicePullback I 0 0 A).val) p z
  rw [nativeCoordinate_sub_prism, Pi.sub_apply]
  exact hEq

#print axioms nativePrism_signed_zero
#print axioms nativePrism_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
