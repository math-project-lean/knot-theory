import KnotHolonomy.Dots.Development.FixedConeBridge.NativeInnerRadialL2
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarReference

/-! Actual native inner localization at a rational-compatible reference.
The entire constructed graph output is retained. Subtracting this minimal
pair from the original maximal pair gives a genuine maximal pair whose value
vanishes near the omitted knot, ready for the separate exterior theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm
open SphereIntegration ReferenceConnection
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Actual output obtained from the finite original minimal graph sum:
the localized old output plus the descended genuine radial commutator. -/
def nativeInnerRadialGraphOutput (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) (u g : H K (n : ℝ)) : H K (n : ℝ) :=
  nativeInnerRadialL2 K (n : ℝ) g +
    nativeWholeSourceDescent K hn ell z₀ b (le_refl (innerRadius K))
      (nativeRadialSourceCommutator K (innerRadius K) (nativeInnerSourceRadial K)
        (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K)
        (wholeRegularCoverL2Map K hn ell z₀ b (le_refl (innerRadius K)) u))

/-- The literal original reference admits this actual inner localized pair
to its minimal graph. No additional analytic or approximation input is used. -/
theorem native_reference_rational_inner_graph (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) (q : ℚ)
    (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ)) (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
      (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ))).graph) :
    (nativeInnerRadialL2 K (n : ℝ) u,nativeInnerRadialGraphOutput K hn ell z₀ b u g) ∈
      (minimalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
        (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
        (referenceConnection_contMDiff K (q : ℝ))).graph := by
  have h := native_maximal_radial_source_mem_minimal K hn ell z₀ b
    (innerRadius_pos K) (le_refl (innerRadius K)) (le_refl (innerRadius K))
    (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
    (referenceConnection_contMDiff K (q : ℝ)) q hcompat 0 contMDiff_const
    (native_reference_normalForm K (q : ℝ)) u g hw (nativeInnerSourceRadial K)
    (nativeInnerSourceRadial_contDiff K) (nativeInnerSourceRadial_hasCompactSupport K)
    (nativeInnerSourceRadial_support_radius K)
  dsimp only at h
  rw [map_add,nativeWholeSourceDescent_innerRadial,nativeWholeSourceDescent_innerRadial] at h
  exact h

theorem native_reference_rational_inner_domain (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) (q : ℚ)
    (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ)) (u : H K (n : ℝ))
    (hu : u ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
      (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ))).domain) :
    nativeInnerRadialL2 K (n : ℝ) u ∈
      (minimalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
        (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
        (referenceConnection_contMDiff K (q : ℝ))).domain := by
  obtain ⟨g,hg⟩ := LinearPMap.mem_domain_iff.mp hu
  exact LinearPMap.mem_domain_iff.mpr ⟨_,native_reference_rational_inner_graph K hn ell z₀ b q hcompat u g hg⟩

/-- The exact exterior remainder remains in the original maximal graph and
has zero value on a true positive core tube. Its output is the literal old
output minus the constructed minimal output, without a support assumption. -/
theorem native_reference_rational_exterior_remainder (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) (q : ℚ)
    (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ)) (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
      (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ))).graph) :
    (u - nativeInnerRadialL2 K (n : ℝ) u,g - nativeInnerRadialGraphOutput K hn ell z₀ b u g) ∈
      (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
        (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
        (referenceConnection_contMDiff K (q : ℝ))).graph ∧
      (∀ᵐ p ∂patchedConeMeasure K (n : ℝ),
        p ∈ complementTubeBall K (nativeInnerCutoffCoreRadius K) →
          (u - nativeInnerRadialL2 K (n : ℝ) u : H K (n : ℝ)) p = 0) := by
  constructor
  · have hi := native_reference_rational_inner_graph K hn ell z₀ b q hcompat u g hw
    have hm := LinearPMap.le_graph_of_le (minimalHessian_le_maximal K
      (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ (referenceConnection K (q : ℝ))
      (referenceConnection_mem_su2 K (q : ℝ)) (referenceConnection_contMDiff K (q : ℝ))) hi
    exact (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀
      (referenceConnection K (q : ℝ)) (referenceConnection_mem_su2 K (q : ℝ))
      (referenceConnection_contMDiff K (q : ℝ))).graph.sub_mem hw hm
  · exact nativeInnerRadialL2_remainder_ae_zero K (n : ℝ) u

end KnotHolonomy.Dots.Development.FixedConeBridge
