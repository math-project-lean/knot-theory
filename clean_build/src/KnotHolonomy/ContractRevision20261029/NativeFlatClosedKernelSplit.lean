import KnotHolonomy.ContractRevision20261029.NativeFlatHessianCoreEnergy

/-! The literal closed/minimal Hessian kernel splits into its scalar and
one-form parts at the original flat connection.  The proof uses only
original compact-core graph approximation and the proved energy splitting.
It does not identify the minimal and maximal domains. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.NativeFlatClosedKernelSplit
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open NativeFlatHessianCoreEnergy

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The scalar projection of a genuine closed/minimal kernel element
belongs to that same kernel.  No a priori differentiability of the kernel
representative is supplied or used. -/
theorem nativeFlat_closedKernel_scalar_projection
    (hflat : ∀ p, complementCurvature K A p = 0)
    (eta : H K nu)
    (heta : (eta,0) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg).graph) :
    (nativeScalarHilbertProjection K nu eta,0) ∈
      (nativeClosedConeHessian K hnu z0 A hA hreg).graph := by
  have hcl := heta
  change (eta,0) ∈ ((nativeClosedConeHessian K hnu z0 A hA hreg).graph : Set (H K nu × H K nu)) at hcl
  rw [nativeClosedConeHessian_graph_coe] at hcl
  change (eta,0) ∈ closure (compactHessianGraph K hnu z0 A hA hreg) at hcl
  rw [← nativeCompactCoreGraphMap_range K hnu z0 A hA hreg] at hcl
  obtain ⟨f,hf,hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  change ∀ n, ∃ u, nativeCompactCoreGraphMap K hnu z0 A hA hreg u = f n at hf
  choose u hu using hf
  have he : (fun n => nativeCompactCoreGraphMap K hnu z0 A hA hreg (u n)) = f := funext hu
  rw [← he] at hlim
  change Tendsto (fun n => (nativeCompactCoreValueMap K hnu z0 (u n),
    nativeCompactCoreHessianMap K hnu z0 A hA hreg (u n))) atTop (𝓝 (eta,0)) at hlim
  have hv : Tendsto (fun n => nativeCompactCoreValueMap K hnu z0
      (nativeCompactScalarCore K nu z0 (u n))) atTop
      (𝓝 (nativeScalarHilbertProjection K nu eta)) := by
    have h := (nativeScalarHilbertProjection K nu).continuous.continuousAt.tendsto.comp hlim.fst_nhds
    simpa only [nativeCompactScalar_value_eq_projection,Function.comp_def] using h
  have hnorm : Tendsto (fun n => ‖nativeCompactCoreHessianMap K hnu z0 A hA hreg
      (nativeCompactScalarCore K nu z0 (u n))‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => nativeFlat_compactHessian_scalar_norm_le K hnu z0 A hA hreg hflat (u n))
    simpa only [norm_zero] using hlim.snd_nhds.norm
  have hb : Tendsto (fun n => nativeCompactCoreHessianMap K hnu z0 A hA hreg
      (nativeCompactScalarCore K nu z0 (u n))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  change (nativeScalarHilbertProjection K nu eta,0) ∈
    ((nativeClosedConeHessian K hnu z0 A hA hreg).graph : Set (H K nu × H K nu))
  rw [nativeClosedConeHessian_graph_coe]
  change (nativeScalarHilbertProjection K nu eta,0) ∈
    closure (compactHessianGraph K hnu z0 A hA hreg)
  rw [← nativeCompactCoreGraphMap_range K hnu z0 A hA hreg]
  apply isClosed_closure.mem_of_tendsto (hv.prodMk_nhds hb)
  exact Filter.Eventually.of_forall (fun n => subset_closure
    ⟨nativeCompactScalarCore K nu z0 (u n),rfl⟩)

/-- Both components remain in the SAME original closed kernel.  The
one-form remainder is obtained by subtraction in the actual graph
submodule, not by a self-adjointness or maximal-domain claim. -/
theorem nativeFlat_closedKernel_split
    (hflat : ∀ p, complementCurvature K A p = 0)
    (eta : H K nu)
    (heta : (eta,0) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg).graph) :
    (nativeScalarHilbertProjection K nu eta,0) ∈
      (nativeClosedConeHessian K hnu z0 A hA hreg).graph ∧
    (eta-nativeScalarHilbertProjection K nu eta,0) ∈
      (nativeClosedConeHessian K hnu z0 A hA hreg).graph := by
  have hs := nativeFlat_closedKernel_scalar_projection K hnu z0 A hA hreg hflat eta heta
  refine ⟨hs,?_⟩
  have h := (nativeClosedConeHessian K hnu z0 A hA hreg).graph.sub_mem heta hs
  simpa only [Prod.mk_sub_mk,sub_zero,sub_self] using h

#print axioms nativeFlat_closedKernel_scalar_projection
#print axioms nativeFlat_closedKernel_split
end KnotHolonomy.ContractRevision20261029.NativeFlatClosedKernelSplit
end
