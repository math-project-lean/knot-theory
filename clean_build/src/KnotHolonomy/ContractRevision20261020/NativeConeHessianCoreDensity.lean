import KnotHolonomy.ContractRevision20261020.NativeManifoldCompactSmoothDensity
import KnotHolonomy.ContractRevision20261020.NativeConeSmoothCoreReconstruction

/-! The literal compact smooth native Hessian domain is dense in the original
fixed-cone H, with the original patched-cone measure and physical coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem nativeCompactHessianGraph_first_dense :
    Dense (Prod.fst '' compactHessianGraph K hnu z₀ A hA hreg) := by
  letI := patchedConeMeasure_isFinite K hnu
  letI : LocallyCompactSpace (Complement K) := (complement_isOpen K).locallyCompactSpace
  have hd := nativeManifold_smoothCompact_L2_dense
    (M := Complement K) (F := RealForm) (𝓡 3) (patchedConeMeasure K nu)
  apply hd.mono
  rintro f ⟨g,hfg,hgs,hgc⟩
  let u := nativeSmoothExtendedFromCoordinates K hnu.ne' z₀ g hgc
  have hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) :=
    nativeSmoothExtendedFromCoordinates_compact K hnu.ne' z₀ g hgc hgs
  let hin := smoothNativeField_memL2 K hnu z₀ u hu
  let hout := compactHessian_output_memL2 K hnu z₀ A hA hreg u hu
  refine ⟨(toH K nu z₀ (smoothNativeField K u) hin,
    toH K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)) hout), ⟨u,hu,rfl⟩, ?_⟩
  change toH K nu z₀ (smoothNativeField K u) hin = f
  apply Lp.ext
  filter_upwards [toH_ae K nu z₀ (smoothNativeField K u) hin,hfg] with p hp hq
  rw [hp]
  exact (congrFun (nativeSmoothExtendedFromCoordinates_coordinates K hnu.ne' z₀ g hgc) p).trans hq.symm

theorem nativeClosedCompactHessianGraph_first_dense :
    Dense (Prod.fst '' closedCompactHessianGraph K hnu z₀ A hA hreg) :=
  (nativeCompactHessianGraph_first_dense K hnu z₀ A hA hreg).mono
    (Set.image_mono subset_closure)

end KnotHolonomy.ContractRevision20261020.NativeFredholm
