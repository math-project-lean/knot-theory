import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFlatCoordinates

/-!
# Genuine native exterior square for the constructed flat associated connection

Regularity of the native derivative is derived in the existing Hom bundle and
then on actual tangent evaluation. Flatness follows from actual local bundle
coordinates and second-derivative symmetry, using the single native exterior
operation already constructed. No alternative curvature or closedness carrier.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set NormedSpace FiberBundle Filter
open scoped Manifold ContDiff Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

local instance nativeFlatComplexTriv_memAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- Actual coordinate fields realize every tangent value via the true chart
derivative; no global frame or extra spanning hypothesis is supplied. -/
theorem nativeChartCoordinateField_mvfderiv (a : M) {p : M}
    (hp : p ∈ (extChartAt I a).source) (u : TangentSpace I p) :
    nativeChartCoordinateField I a (mvfderiv I (extChartAt I a) p u) p = u := by
  unfold nativeChartCoordinateField
  rw [VectorField.mpullback_apply, mvfderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  exact (isInvertible_mfderiv_extChartAt hp).inverse_apply_eq.mpr rfl

/-- The genuine native derivative of a smooth section has smooth evaluation
on the actual tangent bundle of the constructed associated bundle. -/
theorem coreChartConnection_evaluation_contMDiff
    (hZ : ∀ (i j : ι) (p : M), p ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ q in 𝓝 p, Z.coordChange i j q = Z.coordChange i j p)
    (σ : (p : M) → Z.Fiber p)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun p => (⟨p, σ p⟩ : Z.TotalSpace))) :
    ContMDiff I.tangent (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TangentBundle I M => (⟨z.proj, coreChartConnection I Z σ z.proj z.2⟩ : Z.TotalSpace)) := by
  have hd : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun p => (⟨p, coreChartConnection I Z σ p⟩ :
        TotalSpace (E →L[ℝ] F) (fun q => TangentSpace I q →L[ℝ] Z.Fiber q))) := by
    apply contMDiffOn_univ.mp
    exact (coreChartConnection_contMDiff I Z hZ).contMDiff.contMDiff
      (by simpa using hσ.contMDiffOn)
  have hp : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  exact (hd.comp hp).clm_bundle_apply contMDiff_id

/-- In an actual parallel bundle chart, the existing coordinate form of the
native derivative agrees as a genuine germ with ordinary fderiv. -/
theorem coreChartConnection_coordinateForm_eventuallyEq
    (hZ : ∀ (i j : ι) (p : M), p ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ q in 𝓝 p, Z.coordChange i j q = Z.coordChange i j p)
    (σ : (p : M) → Z.Fiber p)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun p => (⟨p, σ p⟩ : Z.TotalSpace)))
    (i : ι) (a : M) {x : E} (hx : x ∈ (extChartAt I a).target)
    (hi : (extChartAt I a).symm x ∈ Z.baseSet i) :
    coordinateBundleForm I Z i (coreChartConnection I Z σ) (extChartAt I a).symm =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fun z => sectionCoordinate Z i σ ((extChartAt I a).symm z)) y) := by
  have hφ : ContinuousAt (extChartAt I a).symm x :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := I) a).mem_nhds hx)).continuousAt
  filter_upwards [(isOpen_extChartAt_target (I := I) a).mem_nhds hx,
    hφ.preimage_mem_nhds ((Z.isOpen_baseSet i).mem_nhds hi)] with y hy hyi
  exact coordinateBundleForm_nativeDerivative I Z hZ i (extChartAt I a).symm σ hyi
    ((hσ _).mdifferentiableAt (by simp))
    (((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a y hy).contMDiffAt
      ((isOpen_extChartAt_target (I := I) a).mem_nhds hy)).mdifferentiableAt (by simp))

/-- Actual smoothness of section coordinates follows from the genuine bundle
chart and inverse manifold chart, on their common real domain. -/
theorem coreChartConnection_sectionCoordinate_contDiffAt
    (σ : (p : M) → Z.Fiber p)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun p => (⟨p, σ p⟩ : Z.TotalSpace)))
    (i : ι) (a : M) {x : E} (hx : x ∈ (extChartAt I a).target)
    (hi : (extChartAt I a).symm x ∈ Z.baseSet i) :
    ContDiffAt ℝ ∞ (fun y => sectionCoordinate Z i σ ((extChartAt I a).symm y)) x := by
  have hs : ContMDiffAt I 𝓘(ℝ, F) ∞ (sectionCoordinate Z i σ) ((extChartAt I a).symm x) :=
    ((Z.localTriv i).contMDiffAt_section_iff hi).mp (hσ _)
  exact (hs.comp x ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a x hx).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hx))).contDiffAt

/-- The existing native derivative form has genuinely smooth coordinate
coefficients. This regularity is proved, not added as an output assumption. -/
theorem coreChartConnection_coordinateForm_contDiffAt
    (hZ : ∀ (i j : ι) (p : M), p ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ q in 𝓝 p, Z.coordChange i j q = Z.coordChange i j p)
    (σ : (p : M) → Z.Fiber p)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun p => (⟨p, σ p⟩ : Z.TotalSpace)))
    (i : ι) (a : M) {x : E} (hx : x ∈ (extChartAt I a).target)
    (hi : (extChartAt I a).symm x ∈ Z.baseSet i) :
    ContDiffAt ℝ ∞ (coordinateBundleForm I Z i (coreChartConnection I Z σ) (extChartAt I a).symm) x := by
  have hf := coreChartConnection_sectionCoordinate_contDiffAt I Z σ hσ i a hx hi
  exact (hf.fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq
    (coreChartConnection_coordinateForm_eventuallyEq I Z hZ σ hσ i a hx hi)

/-- The actual native covariant differential squares to zero on every smooth
section of the already constructed flat associated bundle. -/
theorem coreChartConnection_exteriorSquare_eq_zero
    (hZ : ∀ (i j : ι) (p : M), p ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ q in 𝓝 p, Z.coordChange i j q = Z.coordChange i j p)
    (σ : (p : M) → Z.Fiber p)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun p => (⟨p, σ p⟩ : Z.TotalSpace))) :
    nativeCovariantExteriorDerivative (coreChartConnection I Z) (coreChartConnection I Z σ)
      ((coreChartConnection_evaluation_contMDiff I Z hZ σ hσ).mdifferentiable (by simp)) = 0 := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  let x := extChartAt I p p
  have hx : x ∈ (extChartAt I p).target := mem_extChartAt_target p
  have hi : (extChartAt I p).symm x ∈ Z.baseSet (Z.indexAt p) := by
    simpa only [x, extChartAt_to_inv] using Z.mem_baseSet_at p
  have hf := coreChartConnection_sectionCoordinate_contDiffAt I Z σ hσ (Z.indexAt p) p hx hi
  have hC := coreChartConnection_coordinateForm_contDiffAt I Z hZ σ hσ (Z.indexAt p) p hx hi
  have he := coreChartConnection_coordinateForm_eventuallyEq I Z hZ σ hσ (Z.indexAt p) p hx hi
  have hc := nativeCovariantExteriorDerivative_flat_chart I Z hZ (Z.indexAt p) p
    (coreChartConnection I Z σ)
    ((coreChartConnection_evaluation_contMDiff I Z hZ σ hσ).mdifferentiable (by simp))
    hx hi (hC.differentiableAt (by simp))
    (mvfderiv I (extChartAt I p) p u) (mvfderiv I (extChartAt I p) p w)
  rw [he.fderiv_eq, (hf.isSymmSndFDerivAt (by simp)).eq, sub_self] at hc
  let value : M → F := fun q =>
    nativeCovariantExteriorDerivative (coreChartConnection I Z) (coreChartConnection I Z σ)
      ((coreChartConnection_evaluation_contMDiff I Z hZ σ hσ).mdifferentiable (by simp)) q
      (nativeChartCoordinateField I p (mvfderiv I (extChartAt I p) p u) q)
      (nativeChartCoordinateField I p (mvfderiv I (extChartAt I p) p w) q)
  change Z.coordChange (Z.indexAt ((extChartAt I p).symm x)) (Z.indexAt p)
    ((extChartAt I p).symm x) (value ((extChartAt I p).symm x)) = 0 at hc
  rw [show (extChartAt I p).symm x = p from extChartAt_to_inv (I := I) p,
    Z.coordChange_self _ _ (Z.mem_baseSet_at p)] at hc
  change value p = 0 at hc
  dsimp only [value] at hc
  rw [nativeChartCoordinateField_mvfderiv I p (mem_extChartAt_source p) u,
    nativeChartCoordinateField_mvfderiv I p (mem_extChartAt_source p) w] at hc
  exact hc

end KnotHolonomy.Dots.Development.GaugeGeometry
