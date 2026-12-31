import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCutoffCommutator
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMinimalDomain

/-! Actual graph approximation for smooth native graph sections bounded on
the inner tube. This is genuine minimal-domain admission, not essential self-adjointness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
variable (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
variable (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
  (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- Actual original-A B output in H for each genuine compact approximation. -/
def cutoffHessianH (u : SmoothExtended K) (n : ℕ) : H K nu :=
  toH K nu z₀ (smoothNativeField K
    (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (cutoffExtended K u n)))
    (compactHessian_output_memL2 K hnu z₀ A hA hreg _ (cutoffExtended_compact K nu z₀ u n))

/-- The H quotient difference is the actual compact commutator class, with a.e. representatives explicit. -/
theorem cutoffHessianH_difference (u : SmoothExtended K) (n : ℕ) :
    cutoffHessianH K hnu z₀ A hA hreg u n -
      cutoffExtendedH K hnu z₀ (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) n =
      cutoffHessianErrorH K hnu z₀ A hA hreg u n := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (cutoffHessianH K hnu z₀ A hA hreg u n)
      (cutoffExtendedH K hnu z₀ (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) n),
    toH_ae K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (cutoffExtended K u n)))
      (compactHessian_output_memL2 K hnu z₀ A hA hreg _ (cutoffExtended_compact K nu z₀ u n)),
    toH_ae K nu z₀ (smoothNativeField K
      (cutoffExtended K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) n))
      (smoothNativeField_memL2 K hnu z₀ _ (cutoffExtended_compact K nu z₀ _ n)),
    toH_ae K nu z₀ (smoothNativeField K (cutoffHessianError K hnu z₀ A hA hreg u n))
      (smoothNativeField_memL2 K hnu z₀ _ (cutoffHessianError_compact K hnu z₀ A hA hreg u n))]
      with p hsub hB hcut herr
  change (cutoffHessianH K hnu z₀ A hA hreg u n) p = _ at hB
  change (cutoffExtendedH K hnu z₀ (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) n) p = _ at hcut
  change (cutoffHessianErrorH K hnu z₀ A hA hreg u n) p = _ at herr
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hB,hcut,herr]
  ext i
  fin_cases i <;> rfl

/-- Genuine output convergence to the actual B value in H; no graph-density assumption is used. -/
theorem cutoffHessianH_tendsto (u : SmoothExtended K)
    (hBu : NativeMemL2 K nu z₀
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)))
    (bound : ℝ) (hbound0 : 0 ≤ bound)
    (hbound : ∀ p ∈ complementTubeBall K (innerRadius K),
      ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ ≤ bound) :
    Tendsto (cutoffHessianH K hnu z₀ A hA hreg u) atTop
      (𝓝 (toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)) hBu)) := by
  have he := cutoffHessianErrorH_tendsto K hnu z₀ A hA hreg u bound hbound0 hbound
  have hc := cutoffExtendedH_tendsto K hnu z₀ (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) hBu
  have hs (n : ℕ) : cutoffHessianH K hnu z₀ A hA hreg u n =
      cutoffHessianErrorH K hnu z₀ A hA hreg u n +
        cutoffExtendedH K hnu z₀ (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u) n :=
    (sub_eq_iff_eq_add).mp (cutoffHessianH_difference K hnu z₀ A hA hreg u n)
  simpa only [← hs,zero_add] using he.add hc

/-- Every term is an actual compact native B graph pair. -/
theorem cutoffExtended_pair_mem_graph (u : SmoothExtended K) (n : ℕ) :
    (cutoffExtendedH K hnu z₀ u n,cutoffHessianH K hnu z₀ A hA hreg u n) ∈
      compactHessianGraph K hnu z₀ A hA hreg :=
  ⟨cutoffExtended K u n,cutoffExtended_compact K nu z₀ u n,rfl⟩

/-- A genuine smooth L2 graph section with bounded inner-tube coefficients is admitted
by an actual compact graph sequence, retaining both nonzero input and nonzero output. -/
theorem boundedInner_smooth_mem_closedCompactHessianGraph (u : SmoothExtended K)
    (hu : NativeMemL2 K nu z₀ (smoothNativeField K u))
    (hBu : NativeMemL2 K nu z₀
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)))
    (bound : ℝ) (hbound0 : 0 ≤ bound)
    (hbound : ∀ p ∈ complementTubeBall K (innerRadius K),
      ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ ≤ bound) :
    (toH K nu z₀ (smoothNativeField K u) hu,
      toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)) hBu) ∈
        closedCompactHessianGraph K hnu z₀ A hA hreg := by
  apply mem_closure_of_tendsto
    ((cutoffExtendedH_tendsto K hnu z₀ u hu).prodMk_nhds
      (cutoffHessianH_tendsto K hnu z₀ A hA hreg u hBu bound hbound0 hbound))
  exact Eventually.of_forall (cutoffExtended_pair_mem_graph K hnu z₀ A hA hreg u)

/-- Exact admission in the existing minimal closed operator, with its actual native B output. -/
theorem boundedInner_smooth_minimal_domain (u : SmoothExtended K)
    (hu : NativeMemL2 K nu z₀ (smoothNativeField K u))
    (hBu : NativeMemL2 K nu z₀
      (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)))
    (bound : ℝ) (hbound0 : 0 ≤ bound)
    (hbound : ∀ p ∈ complementTubeBall K (innerRadius K),
      ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ ≤ bound) :
    ∃ h : toH K nu z₀ (smoothNativeField K u) hu ∈ (minimalHessian K hnu z₀ A hA hreg).domain,
      minimalHessian K hnu z₀ A hA hreg ⟨toH K nu z₀ (smoothNativeField K u) hu,h⟩ =
        toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)) hBu := by
  have hg : (toH K nu z₀ (smoothNativeField K u) hu,
      toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)) hBu) ∈
        (minimalHessian K hnu z₀ A hA hreg).graph := by
    change _ ∈ ((minimalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu))
    rw [minimalHessian_graph]
    exact boundedInner_smooth_mem_closedCompactHessianGraph K hnu z₀ A hA hreg u hu hBu bound hbound0 hbound
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  exact ⟨hd,((LinearPMap.image_iff hd).mpr hg).symm⟩

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
