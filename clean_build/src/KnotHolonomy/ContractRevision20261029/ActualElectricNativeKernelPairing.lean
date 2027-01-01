import KnotHolonomy.ContractRevision20261029.ActualElectricNativeForcedEvolution

/-! The SAME maximal output annihilates the kernel of the original
closed minimal Hessian. This follows from the literal adjoint graph;
self-adjoint domain equality is unnecessary. No kernel component of
the actual electric value is asserted to vanish. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualElectricNativeKernelPairing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm

section NativeKernel
variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem nativeClosedHessian_maximal_output_orthogonal_kernel
    (x y eta : H K nu)
    (hxy : (x,y) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph)
    (heta : (eta,0) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg).graph) :
    inner ℝ y eta = 0 := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
    (nativeClosedConeHessian_dense_domain K hnu z0 A hA hreg),Submodule.mem_adjoint_iff] at hxy
  have h := hxy eta 0 heta
  change inner ℝ (0 : H K nu) x-inner ℝ eta y = 0 at h
  rw [real_inner_comm]
  simpa only [inner_zero_left,zero_sub,neg_eq_zero] using h
end NativeKernel

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualElectricNativeMaximal

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

set_option backward.isDefEq.respectTransparency true in
/-- On one full-measure time set, the SAME actual full maximal output
is orthogonal to every true closed-domain kernel vector of the original
operator. The scalar part of either the output or the kernel is retained. -/
theorem actualWeakElectricHessian_kernel_pairing_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      ∃ houtput : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (actualWeakNativeElectricHessianField S hS hAbelian u z0 side t),
      ∀ eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
        (eta,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (nu := (nu : ℝ))
          (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
          (S.boundary side).property.1 (S.boundary side).property.2).graph →
        inner ℝ (toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeElectricHessianField S hS hAbelian u z0 side t) houtput) eta = 0 := by
  filter_upwards [actualWeakElectric_native_maximal_ae S hS hAbelian u z0 side] with t ht
  obtain ⟨_,hvalue,houtput,hgraph⟩ := ht
  refine ⟨houtput,?_⟩
  intro eta heta
  have h := nativeClosedHessian_maximal_output_orthogonal_kernel
    (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    _ _ eta hgraph heta
  exact h

#print axioms nativeClosedHessian_maximal_output_orthogonal_kernel
#print axioms actualWeakElectricHessian_kernel_pairing_ae
end KnotHolonomy.ContractRevision20261029.ActualElectricNativeKernelPairing
end
