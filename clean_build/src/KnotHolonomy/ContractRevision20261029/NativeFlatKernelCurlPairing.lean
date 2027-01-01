import KnotHolonomy.ContractRevision20261029.NativeFlatClosedKernelSplit
import KnotHolonomy.ContractRevision20261029.ActualElectricNativeKernelPairing

/-! Exact one-form output cancellation against the one-form part of an
original closed kernel element.  The source pair belongs to the original
maximal/adjoint graph; equality of maximal and minimal domains is not used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.NativeFlatKernelCurlPairing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open NativeFlatHessianCoreEnergy NativeFlatClosedKernelSplit ActualElectricNativeKernelPairing

theorem nativeScalarFiberProjection_orthogonal (v w : RealForm) :
    inner ℝ (nativeScalarFiberProjection v) (w-nativeScalarFiberProjection w) = 0 := by
  simp [nativeScalarFiberProjection,zeroFormInclusion,PiLp.inner_apply,Fin.sum_univ_succ]

private theorem scalarProjectionLp_orthogonal {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (v w : Lp RealForm 2 mu) :
    inner ℝ (nativeScalarFiberProjection.compLpL 2 mu v)
      (w-nativeScalarFiberProjection.compLpL 2 mu w) = 0 := by
  change (∫ x, inner ℝ (nativeScalarFiberProjection.compLpL 2 mu v x)
    ((w-nativeScalarFiberProjection.compLpL 2 mu w) x) ∂mu) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [nativeScalarFiberProjection.coeFn_compLpL v,
    nativeScalarFiberProjection.coeFn_compLpL w,
    Lp.coeFn_sub w (nativeScalarFiberProjection.compLpL 2 mu w)] with x hv hw hsub
  rw [hsub,Pi.sub_apply,hv,hw]
  exact nativeScalarFiberProjection_orthogonal (v x) (w x)

/-- The actual scalar coordinate projection is orthogonal to the actual
one-form remainder in the unchanged original native L2 Hilbert space. -/
theorem nativeScalarHilbertProjection_orthogonal (K : Representative) (nu : ℝ)
    (v w : H K nu) :
    inner ℝ (nativeScalarHilbertProjection K nu v)
      (w-nativeScalarHilbertProjection K nu w) = 0 :=
  scalarProjectionLp_orthogonal (patchedConeMeasure K nu) v w

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- For any genuine original maximal output, its one-form block pairs to
zero with the one-form part of each true closed/minimal kernel vector.
The scalar output and scalar kernel component have been removed only by
the proved orthogonal splitting, not by a scalar constraint assumption. -/
theorem nativeFlat_closedKernel_curl_pairing
    (hflat : ∀ p, complementCurvature K A p = 0)
    (x y eta : H K nu)
    (hxy : (x,y) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph)
    (heta : (eta,0) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg).graph) :
    inner ℝ (y-nativeScalarHilbertProjection K nu y)
      (eta-nativeScalarHilbertProjection K nu eta) = 0 := by
  have hker := (nativeFlat_closedKernel_split K hnu z0 A hA hreg hflat eta heta).2
  have hz := nativeClosedHessian_maximal_output_orthogonal_kernel K hnu z0 A hA hreg
    x y (eta-nativeScalarHilbertProjection K nu eta) hxy hker
  rw [inner_sub_left,hz,nativeScalarHilbertProjection_orthogonal,sub_zero]

#print axioms nativeScalarFiberProjection_orthogonal
#print axioms nativeScalarHilbertProjection_orthogonal
#print axioms nativeFlat_closedKernel_curl_pairing
end KnotHolonomy.ContractRevision20261029.NativeFlatKernelCurlPairing
end
