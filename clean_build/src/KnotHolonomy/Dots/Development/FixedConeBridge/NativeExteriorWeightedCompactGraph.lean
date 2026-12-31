import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorCompactField
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorDensityL2

/-! Genuine compact realization of the actual reciprocal-density return.
The explicit maximal-pair hypotheses in the final structural consumers must
be supplied by the separate native weak pairing bridge. They are not assumed
to follow from L2 roundtrip alone. In application all maps use the outer
plateau that is one near the entire fixed support of the approximants. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Actual reciprocal-density multiplication in the real Schwartz carrier. -/
def nativeExteriorWeightedSchwartz (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) : 𝓢(Spatial, RealForm) :=
  SchwartzMap.smulLeftCLM RealForm (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt) f

theorem nativeExteriorWeightedSchwartz_apply (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) (x : Spatial) :
    nativeExteriorWeightedSchwartz K hnu z₀ hR hRt f x =
      nativeExteriorInverseDensityWeight K hnu z₀ hR hRt x • f x :=
  SchwartzMap.smulLeftCLM_apply_apply
    (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt).hasTemperateGrowth f x

theorem nativeExteriorWeightedSchwartz_tsupport (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) :
    tsupport (nativeExteriorWeightedSchwartz K hnu z₀ hR hRt f) ⊆ tsupport f :=
  (SchwartzMap.tsupport_smulLeftCLM_subset _ f).trans inter_subset_left

theorem nativeExteriorWeightedSchwartz_toLp (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) :
    (nativeExteriorWeightedSchwartz K hnu z₀ hR hRt f).toLp 2 volume =
      spatialRealScalarProduct (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt) (f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(nativeExteriorWeightedSchwartz K hnu z₀ hR hRt f).coeFn_toLp 2 volume,
    spatialRealScalarProduct_ae (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt)
      (f.toLp 2 volume), f.coeFn_toLp 2 volume] with x hl hr hf
  rw [hl,hr,hf,nativeExteriorWeightedSchwartz_apply]

/-- A genuine original compact smooth zero-form/one-form field realizing
the actual weighted return, with every outer cutoff factor retained. -/
def nativeExteriorWeightedCompactField (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) : SmoothExtended K :=
  nativeExteriorCompactField K hnu z₀ hR hRt (nativeExteriorWeightedSchwartz K hnu z₀ hR hRt f)

theorem nativeExteriorWeightedCompactField_coordinates (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) :
    fieldCoordinates K nu z₀ (smoothNativeField K (nativeExteriorWeightedCompactField K hnu z₀ hR hRt f)) =
      (fun p => nativeExteriorPlateau K z₀ hR hRt p •
        (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt (nativeSpatialCoordinates K z₀ p) •
          f (nativeSpatialCoordinates K z₀ p))) := by
  rw [nativeExteriorWeightedCompactField,nativeExteriorCompactField_coordinates]
  funext p
  simp only [nativeExteriorSchwartzCoefficient,nativeExteriorWeightedSchwartz_apply]

theorem nativeExteriorWeightedCompactField_hasCompactSupport (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) :
    HasCompactSupport (fieldCoordinates K nu z₀
      (smoothNativeField K (nativeExteriorWeightedCompactField K hnu z₀ hR hRt f))) :=
  nativeExteriorCompactField_hasCompactSupport K hnu z₀ hR hRt _

theorem nativeExteriorWeightedCompactField_toH (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) :
    toH K nu z₀ (smoothNativeField K (nativeExteriorWeightedCompactField K hnu.ne' z₀ hR hRt f))
      (smoothNativeField_memL2 K hnu z₀ _
        (nativeExteriorWeightedCompactField_hasCompactSupport K hnu.ne' z₀ hR hRt f)) =
      nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (f.toLp 2 volume) := by
  change toH K nu z₀ (smoothNativeField K (nativeExteriorCompactField K hnu.ne' z₀ hR hRt
    (nativeExteriorWeightedSchwartz K hnu.ne' z₀ hR hRt f))) _ = _
  rw [nativeExteriorCompactField_toH K hnu z₀ hR hRt,nativeExteriorWeightedSchwartz_toLp]
  rfl

/-- Literal original compact graph admission of the weighted reconstruction. -/
theorem nativeExteriorWeightedCompactField_mem_minimal_graph (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : 𝓢(Spatial, RealForm)) :
    (nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (f.toLp 2 volume),
      toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
        (nativeExteriorWeightedCompactField K hnu.ne' z₀ hR hRt f)))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg _
          (nativeExteriorWeightedCompactField_hasCompactSupport K hnu.ne' z₀ hR hRt f))) ∈
      (minimalHessian K hnu z₀ A hA hreg).graph := by
  have h := nativeExteriorCompactField_mem_minimal_graph K hnu z₀ hR hRt A hA hreg
    (nativeExteriorWeightedSchwartz K hnu.ne' z₀ hR hRt f)
  rw [nativeExteriorWeightedSchwartz_toLp] at h
  exact h

/-- If the separate genuine weak bridge supplies a maximal pair for a
compact returned test, uniqueness identifies its output with the original
compact Hessian output. No output support assumption is used. -/
theorem nativeExteriorWeightedCompactPair_mem_minimal (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : 𝓢(Spatial, RealForm)) (G : RealSpatialL2)
    (hm : (nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (f.toLp 2 volume),
      nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt G) ∈
        (maximalHessian K hnu z₀ A hA hreg).graph) :
    (nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (f.toLp 2 volume),
      nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt G) ∈
        (minimalHessian K hnu z₀ A hA hreg).graph := by
  have hc := nativeExteriorWeightedCompactField_mem_minimal_graph K hnu z₀ hR hRt A hA hreg f
  have hcm := LinearPMap.le_graph_of_le (minimalHessian_le_maximal K hnu z₀ A hA hreg) hc
  have he := (maximalHessian K hnu z₀ A hA hreg).mem_graph_snd_inj hcm hm rfl
  rwa [he] at hc

/-- The actual closed native minimal graph contains the returned limit of
compact pairs once every approximant has its genuine native weak-pair proof.
This is a structural consumer of that explicit bridge, not a replacement for it. -/
theorem nativeExteriorWeightedGraphLimit_mem_minimal (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : ℕ → 𝓢(Spatial, RealForm)) (g : ℕ → RealSpatialL2) (U G : RealSpatialL2)
    (hm : ∀ n, (nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt ((f n).toLp 2 volume),
      nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt (g n)) ∈
        (maximalHessian K hnu z₀ A hA hreg).graph)
    (ht : Tendsto (fun n => ((f n).toLp 2 volume,g n)) atTop (𝓝 (U,G))) :
    (nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt U,
      nativeExteriorWeightedReturnL2 K hnu.ne' z₀ hR hRt G) ∈
        (minimalHessian K hnu z₀ A hA hreg).graph := by
  have hlimit := nativeExteriorWeightedReturnL2_graph_tendsto K hnu.ne' z₀ hR hRt ht
  have hpairs (n : ℕ) :=
    nativeExteriorWeightedCompactPair_mem_minimal K hnu z₀ hR hRt A hA hreg (f n) (g n) (hm n)
  exact (minimalHessian_isClosed K hnu z₀ A hA hreg).mem_of_tendsto
    hlimit (Eventually.of_forall hpairs)

end KnotHolonomy.Dots.Development.FixedConeBridge
