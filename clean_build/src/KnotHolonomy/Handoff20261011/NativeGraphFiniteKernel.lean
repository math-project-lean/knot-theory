import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphDomain
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Finite kernel of the literal native minimal operator

The kernel is restricted inside the existing complete maximum-norm graph.
Its value projection is an isometry because the original operator output is
zero. Compactness then makes the identity on that exact kernel compact.
The second theorem transports finite dimensionality to the kernel of the
pre-existing partial-map domain, whose inherited value norm is unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.NativeGraphFiniteKernel
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The actual graph-output kernel is finite dimensional whenever its original
value projection is compact. The actual family consumer supplies compactness. -/
theorem nativeGraphOutput_kernel_finiteDimensional
    (hc : IsCompactOperator (nativeGraphValue K hnu z₀ A hA hreg)) :
    FiniteDimensional ℝ (nativeGraphOutput K hnu z₀ A hA hreg).ker := by
  let T := nativeGraphOutput K hnu z₀ A hA hreg
  let i := nativeGraphValue K hnu z₀ A hA hreg
  let f : T.ker →ₗᵢ[ℝ] H K nu :=
    { i.toLinearMap.comp T.ker.subtype with
      norm_map' := by
        intro u
        have hu : nativeGraphOutput K hnu z₀ A hA hreg u.val = 0 := u.property
        change ‖nativeGraphValue K hnu z₀ A hA hreg u.val‖ = ‖u.val‖
        rw [norm_nativeGraphDomain, hu, norm_zero, max_eq_left (norm_nonneg _)] }
  have hf : IsCompactOperator f := hc.comp_clm T.ker.subtypeL
  obtain ⟨C, hC, hCf⟩ := hf
  apply FiniteDimensional.of_isCompactOperator_id
  exact ⟨f ⁻¹' C, f.isometry.isClosedEmbedding.isCompact_preimage hC, hCf⟩

/-- Finite dimensionality concerns the original minimal partial operator's
literal kernel, obtained by its original domain-to-graph map. -/
theorem nativeMinimal_kernel_finiteDimensional
    (hc : IsCompactOperator (nativeGraphValue K hnu z₀ A hA hreg)) :
    FiniteDimensional ℝ (minimalHessian K hnu z₀ A hA hreg).toFun.ker := by
  let T := nativeGraphOutput K hnu z₀ A hA hreg
  let L := minimalHessian K hnu z₀ A hA hreg
  letI : FiniteDimensional ℝ T.ker :=
    nativeGraphOutput_kernel_finiteDimensional K hnu z₀ A hA hreg hc
  let j : L.toFun.ker →ₗ[ℝ] T.ker :=
    { toFun := fun u => ⟨nativeDomainToGraph K hnu z₀ A hA hreg u.val, u.property⟩
      map_add' := fun u v => Subtype.ext
        (map_add (nativeDomainToGraph K hnu z₀ A hA hreg) u.val v.val)
      map_smul' := fun c u => Subtype.ext
        (map_smul (nativeDomainToGraph K hnu z₀ A hA hreg) c u.val) }
  have hj : Function.Injective j := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : T.ker => (w.val.val.1 : H K nu)) huv
  exact FiniteDimensional.of_injective (V₂ := T.ker) j hj

end KnotHolonomy.Handoff20261011.NativeGraphFiniteKernel
