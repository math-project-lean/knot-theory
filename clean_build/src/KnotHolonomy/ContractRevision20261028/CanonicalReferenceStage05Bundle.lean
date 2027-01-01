import KnotHolonomy.ContractRevision20261024.NativeReducedCurvatureIntegrability
import KnotHolonomy.ContractRevision20261028.CanonicalReferenceStage04Bundle

/-! E26 canonical reference exact-body qualification stage. Only import headers and anonymous scope boundaries differ. No claim of qualification or adoption before actual native gates. -/

/- BEGIN EXACT BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedIntegrability -/
section

/-!
Apply the existing verified general complex-line Cartan regularity and original
source area-ratio theorems to EVERY ORIGINAL G/E/R/H/b. The actual original
ReducedCompatible supplies its native smoothness and GlobalComplexLeibniz;
there is no new local regularity, tensoriality or integrability premise.

The historical CharacteristicData wrapper unnecessarily requires an ambient
bulk reference. Here the already proved inner results are applied directly,
so the original all-H/b result also applies in the explicit canonical epoch.
No original predicate is changed, and no new curvature calculus is reproved.
Original minus-imaginary sign, 2*pi normalization, sourceBasis, actual reference
area and properSourceAreaMeasure are retained. Integrality and independence
remain separate from this actual finite-core integrability result.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeComplexConnectionLocality
open KnotHolonomy.ContractRevision20261024.NativeComplexCurvatureLocalFrame
open KnotHolonomy.ContractRevision20261024.NativeComplexCurvatureRegularity
open KnotHolonomy.ContractRevision20261024.NativeProperSourceFrame
open KnotHolonomy.ContractRevision20261024.NativeCurvatureRealForm
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedGlobalConnection
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedFramedReference

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedIntegrability

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)
variable (H : ReducedLineGeometry E R) (b : ReducedConnection E H)

/-- Pull back the EXISTING actual scalar-curvature tensor by the ORIGINAL
surfaceCore differential. All original reduced geometries are admitted. -/
def actualOriginalReducedSourceTensor (hb : ReducedCompatible E H b) (p : PuncturedSource d) :
    TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p →L[ℝ] ℂ := by
  letI := G.surfaceT2
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative b ∞ := hb.1
  let D := mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p
  let B := scalarCurvatureTensor (𝓡 2) b (surfaceCore d p)
  let A : TangentSpace (𝓡∂ 2) p →ₗ[ℝ] TangentSpace (𝓡∂ 2) p →ₗ[ℝ] ℂ :=
    { toFun := fun u => (B (D u)).toLinearMap.comp D.toLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  exact A.toContinuousBilinearMap

/-- Literal equality with the original extension-based scalar. -/
theorem actualOriginalReducedSourceTensor_apply (hb : ReducedCompatible E H b)
    (p : PuncturedSource d) (v w : TangentSpace (𝓡∂ 2) p) :
    actualOriginalReducedSourceTensor G E R H b hb p v w =
      letI := G.surfaceCharts
      reducedCurvatureScalar E H b (surfaceCore d p)
        (mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p v)
        (mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p w) := by
  letI := G.surfaceT2
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative b ∞ := hb.1
  change scalarCurvatureTensor (𝓡 2) b (surfaceCore d p)
    (mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p v)
    (mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p w) = _
  rw [scalarCurvatureTensor_apply]
  rfl

theorem actualOriginalReducedSourceTensor_self (hb : ReducedCompatible E H b)
    (p : PuncturedSource d) (v : TangentSpace (𝓡∂ 2) p) :
    actualOriginalReducedSourceTensor G E R H b hb p v v = 0 := by
  letI := G.surfaceT2
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative b ∞ := hb.1
  change scalarCurvatureTensor (𝓡 2) b (surfaceCore d p)
    (mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p v)
    (mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p v) = 0
  exact scalarCurvatureTensor_self (𝓡 2) b _ _

/-- The SAME scalar on the already verified actual smooth source frame. -/
def actualOriginalReducedFrameScalar (p : PuncturedSource d) : ℂ := by
  letI := G.surfaceCharts
  exact reducedCurvatureScalar E H b (surfaceCore d p)
    (mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p (sourceCoordinateFrame d p 0))
    (mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p (sourceCoordinateFrame d p 1))

/-- Supply the actual original native/complex laws to the verified GENERAL
scalar-curvature regularity theorem; no preferred-selector regularity is used. -/
theorem actualOriginalReducedFrameScalar_smooth (hb : ReducedCompatible E H b) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (actualOriginalReducedFrameScalar G E R H b) := by
  letI := G.surfaceT2
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := H.fiberBundle
  letI := H.complexBundle
  letI := H.realBundle
  letI := H.smoothBundle
  letI : CovariantDerivative.ContMDiffCovariantDerivative b ∞ := hb.1
  have hL : GlobalComplexLeibniz (𝓡 2) b := hb.2.1
  let X (i : Fin 2) (p : PuncturedSource d) :=
    mfderiv (𝓡∂ 2) (𝓡 2) (surfaceCore d) p (sourceCoordinateFrame d p i)
  have hX (i : Fin 2) : ContMDiff (𝓡∂ 2) (𝓡 2).tangent ∞
      (fun p => (⟨surfaceCore d p, X i p⟩ : TangentBundle (𝓡 2) (Surface d))) := by
    exact (G.surfaceCore_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (sourceCoordinateField_smooth d (EuclideanSpace.basisFun (Fin 2) ℝ i))
  exact scalarCurvature_evaluation_smooth (𝓡 2) b (𝓡∂ 2)
    hL G.surfaceCore_smooth (X 0) (X 1) (hX 0) (hX 1)

/-- The existing actual area-ratio theorem retains the ORIGINAL sign,
2*pi factor, sourceBasis, actual reference area and full source carrier. -/
theorem actualOriginalReducedDensity_eq_frame (hb : ReducedCompatible E H b)
    (p : PuncturedSource d) :
    reducedC1Density E H b p =
      -(actualOriginalReducedFrameScalar G E R H b p).im / (2 * Real.pi) := by
  have h := normalizedBilinear_sourceBasis d p (actualOriginalReducedSourceTensor G E R H b hb p)
    (actualOriginalReducedSourceTensor_self G E R H b hb p)
  simpa only [actualOriginalReducedSourceTensor_apply, reducedC1Density,
    actualOriginalReducedFrameScalar] using h

theorem actualOriginalReducedDensity_continuous (hb : ReducedCompatible E H b) :
    Continuous (reducedC1Density E H b) := by
  have he : reducedC1Density E H b =
      fun p => -(actualOriginalReducedFrameScalar G E R H b p).im / (2 * Real.pi) :=
    funext (actualOriginalReducedDensity_eq_frame G E R H b hb)
  rw [he]
  exact (Complex.continuous_im.comp
    (actualOriginalReducedFrameScalar_smooth G E R H b hb).continuous).neg.div_const (2 * Real.pi)

/-- All ORIGINAL compatible reduced connections on all ORIGINAL H are
integrable for the SAME original properSourceAreaMeasure. -/
theorem actualOriginalReducedReference_LIntegrable (hb : ReducedCompatible E H b) :
    LIntegrable E H b :=
  properSource_continuous_integrable d (actualOriginalReducedDensity_continuous G E R H b hb)

/-- In particular every ORIGINAL framed reference supplies the literal
LIntegrable conjunct; no ambient reference is needed for this line assertion. -/
theorem actualOriginalFramedReducedReference_LIntegrable
    (F : ReducedBoundaryFraming E H) (hb : ReducedFramedReference E H F b) :
    LIntegrable E H b :=
  actualOriginalReducedReference_LIntegrable G E R H b hb.1

/-- The previously constructed SAME original H/F/b now has this original
integrability output by applying the all-reference theorem. -/
theorem actualGenericReducedGlobalConnection_LIntegrable
    (hR : ReductionEndCondition E R) :
    LIntegrable E (actualGenericReducedLineGeometry G E R)
      (actualGenericReducedGlobalConnection G E R hR) :=
  actualOriginalReducedReference_LIntegrable G E R
    (actualGenericReducedLineGeometry G E R) (actualGenericReducedGlobalConnection G E R hR)
    (actualGenericReducedGlobalConnection_compatible G E R hR)

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedIntegrability
end
end

/- BEGIN EXACT BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrame -/
section

/-!
Canonical SU(2) normalization of an ORIGINAL actual bundle frame, using its
first physical vector, the SAME Hermitian metric and the SAME normalized
complex determinant. The frame is defined on its original base set. Neither
the bundle nor either prescribed end framing is changed.

For each original E, this supplies the normalized outer and inner frames and
proves literal equality with both given frames at EVERY original EndTime,
including zero. No new reference predicate/contract epoch is defined here.
Local smoothness, a uniform compact collar, an actual patched reference and
relative characteristic-integral comparison remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors
open KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrame

universe u
section OriginalFrame
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
variable [IsManifold (𝓡 4) ∞ M]
variable (B : NativeSU2Bundle.{u} M)
variable (e : Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Normalize the actual first column by its original positive length. -/
def actualCanonicalFrameUnit (x : M) : B.Fiber x :=
  ((‖actualFrameFirstVector B e x‖ : ℂ)⁻¹) • actualFrameFirstVector B e x

theorem actualCanonicalFrameUnit_norm (x : M) (hx : x ∈ e.baseSet) :
    ‖actualCanonicalFrameUnit B e x‖ = 1 := by
  have hn : ‖actualFrameFirstVector B e x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (actualFrameFirstVector_ne_zero B e x hx)
  simp only [actualCanonicalFrameUnit, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

/-- The second column is forced by the original determinant; no phase or
square-root choice is introduced. -/
def actualCanonicalFrame (x : M) (hx : x ∈ e.baseSet) :
    SU2Model ≃ₗᵢ[ℂ] B.Fiber x :=
  actualNativeUnitFrame B x (actualCanonicalFrameUnit B e x)
    (actualCanonicalFrameUnit_norm B e x hx)

theorem actualCanonicalFrame_first (x : M) (hx : x ∈ e.baseSet) :
    actualCanonicalFrame B e x hx (EuclideanSpace.basisFun (Fin 2) ℂ 0) =
      actualCanonicalFrameUnit B e x :=
  actualNativeUnitFrame_first B x _ _

theorem actualCanonicalFrame_inner (x : M) (hx : x ∈ e.baseSet)
    (v w : SU2Model) :
    inner ℂ (actualCanonicalFrame B e x hx v) (actualCanonicalFrame B e x hx w) =
      inner ℂ v w :=
  (actualCanonicalFrame B e x hx).inner_map_map v w

theorem actualCanonicalFrame_determinant (x : M) (hx : x ∈ e.baseSet)
    (v w : SU2Model) :
    B.determinant x ![actualCanonicalFrame B e x hx v,
      actualCanonicalFrame B e x hx w] = v 0 * w 1 - v 1 * w 0 :=
  actualNativeUnitFrame_determinant B x _ _ v w

private theorem canonicalFrame_eq_of_original_unitary
    (x : M) (hx : x ∈ e.baseSet)
    (hi : ∀ v w : SU2Model,
      inner ℂ (e.symmL ℂ x v) (e.symmL ℂ x w) = inner ℂ v w)
    (hd : ∀ v w : SU2Model,
      B.determinant x ![e.symmL ℂ x v, e.symmL ℂ x w] =
        v 0 * w 1 - v 1 * w 0) (v : SU2Model) :
    actualCanonicalFrame B e x hx v = e.symmL ℂ x v := by
  let f : SU2Model →ₗᵢ[ℂ] B.Fiber x :=
    (e.symmL ℂ x).toLinearMap.isometryOfInner hi
  have hn : ‖actualFrameFirstVector B e x‖ = 1 :=
    (f.norm_map (EuclideanSpace.basisFun (Fin 2) ℂ 0)).trans (by simp)
  have hu : actualCanonicalFrameUnit B e x = actualFrameFirstVector B e x := by
    simp only [actualCanonicalFrameUnit, hn, Complex.ofReal_one, inv_one, one_smul]
  have hc : actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
      (actualCanonicalFrameUnit_norm B e x hx) (e.symmL ℂ x v) = v := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change actualNativeDeterminantCoordinates B x (actualCanonicalFrameUnit B e x)
        (e.symmL ℂ x v) (0 : Fin 2) = v 0
      rw [actualNativeDeterminantCoordinates_zero, hu]
      exact (hi (EuclideanSpace.basisFun (Fin 2) ℂ 0) v).trans
        (EuclideanSpace.basisFun_inner (ι := Fin 2) (𝕜 := ℂ) v (0 : Fin 2))
    · change actualNativeDeterminantCoordinates B x (actualCanonicalFrameUnit B e x)
        (e.symmL ℂ x v) (1 : Fin 2) = v 1
      rw [actualNativeDeterminantCoordinates_one, hu]
      change B.determinant x ![e.symmL ℂ x (EuclideanSpace.basisFun (Fin 2) ℂ 0),
        e.symmL ℂ x v] = v 1
      rw [hd]
      simp
  apply (actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
    (actualCanonicalFrameUnit_norm B e x hx)).injective
  change (actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
      (actualCanonicalFrameUnit_norm B e x hx))
    ((actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
      (actualCanonicalFrameUnit_norm B e x hx)).symm v) = _
  rw [LinearIsometryEquiv.apply_symm_apply, hc]

end OriginalFrame

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- SAME given outer frame at all original times; the original end fields
supply both unitary and determinant-one premises directly. -/
theorem actualCanonicalOuterFrame_originalEnd (p : UnitS3 × EndTime) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualCanonicalFrame E.bundle E.outer (outerEnd d p)
      (E.outer_end ⟨p, rfl⟩) v = E.outer.symmL ℂ (outerEnd d p) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact canonicalFrame_eq_of_original_unitary E.bundle E.outer (outerEnd d p)
    (E.outer_end ⟨p, rfl⟩) (E.outer_unitary p) (E.outer_determinant p) v

/-- SAME given inner frame at all original times, including time zero. -/
theorem actualCanonicalInnerFrame_originalEnd (p : UnitS3 × EndTime) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualCanonicalFrame E.bundle E.inner (innerEndMap d p)
      (E.inner_end ⟨p, rfl⟩) v = E.inner.symmL ℂ (innerEndMap d p) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact canonicalFrame_eq_of_original_unitary E.bundle E.inner (innerEndMap d p)
    (E.inner_end ⟨p, rfl⟩) (E.inner_unitary p) (E.inner_determinant p) v

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrame
end
end

/- BEGIN EXACT BODY 3: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrameRegularity -/
section

/-!
The canonical normalization uses the given ORIGINAL frame on its actual
original baseSet. A local bump supplies the global section needed by the
original determinant-smoothness axiom, without replacing that local frame by
a separately chosen relative section. The resulting inverse coefficient map
and physical frame are jointly smooth in the SAME original bundle topology.

The actual outer/inner corollaries keep the supplied E and both entire end
framings. No reference predicate is changed and no characteristic-integral
comparison or reference existence is asserted by this local regularity step.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors
open KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame
open KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrameRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrame

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrameRegularity

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
section OriginalFrame
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
variable [IsManifold (𝓡 4) ∞ M]
variable (B : NativeSU2Bundle.{u} M)
variable (e : Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Coefficients of the SAME canonical frame in the original local chart. -/
def actualCanonicalFrameMatrix (x : M) : SU2Model →L[ℝ] SU2Model :=
  ((actualNativeDeterminantCoordinates B x (actualCanonicalFrameUnit B e x)).comp
    (e.symmL ℂ x)).restrictScalars ℝ

theorem actualCanonicalFrameMatrix_on_domain (q : actualFrameDomain B e) :
    actualCanonicalFrameMatrix B e q.val =
      actualNativeSectionMatrix B (actualFrameFirstVector B e)
        (actualFrameDomain B e) e q := rfl

theorem actualCanonicalFrameMatrix_isInvertible (x : M) (hx : x ∈ e.baseSet) :
    (actualCanonicalFrameMatrix B e x).IsInvertible := by
  rw [actualCanonicalFrameMatrix_on_domain B e ⟨x, hx⟩]
  exact actualNativeSectionMatrix_isInvertible B (actualFrameFirstVector B e)
    (actualFrameDomain B e)
    (fun q => actualFrameFirstVector_ne_zero B e q.val q.property) e ⟨x, hx⟩ hx

theorem actualCanonicalFrameMatrix_inverse_apply (x : M) (hx : x ∈ e.baseSet)
    (v : SU2Model) :
    (actualCanonicalFrameMatrix B e x).inverse v =
      (e (TotalSpace.mk' SU2Model x (actualCanonicalFrame B e x hx v))).2 := by
  simpa only [actualCanonicalFrameMatrix, actualCanonicalFrame, actualCanonicalFrameUnit,
    actualNativeSectionMatrix, actualNativeSectionWeight] using
    (actualNativeSectionMatrix_inverse_apply B (actualFrameFirstVector B e)
      (actualFrameDomain B e)
      (fun q => actualFrameFirstVector_ne_zero B e q.val q.property) e ⟨x, hx⟩ hx v)

/-- Totalization is used only to express ordinary local sections; every law
and derivative below is restricted to the given original frame domain. -/
def actualCanonicalFrameMap (x : M) : SU2Model →L[ℂ] B.Fiber x := by
  classical
  exact if hx : x ∈ e.baseSet then
    (actualCanonicalFrame B e x hx).toContinuousLinearEquiv.toContinuousLinearMap else 0

theorem actualCanonicalFrameMap_apply (x : M) (hx : x ∈ e.baseSet) (v : SU2Model) :
    actualCanonicalFrameMap B e x v = actualCanonicalFrame B e x hx v := by
  simp only [actualCanonicalFrameMap, dif_pos hx]
  rfl

variable [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- The original local frame itself is normalized; a bump only globalizes its
germ so that the original global determinant axiom applies legitimately. -/
theorem actualCanonicalFrameMatrix_smoothAt (x : M) (hx : x ∈ e.baseSet) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞
      (actualCanonicalFrameMatrix B e) x := by
  have hd : Disjoint e.baseSetᶜ ({x} : Set M) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    exact hy (by simpa only [Set.mem_singleton_iff.mp hyx] using hx)
  obtain ⟨b, hbzero, hbone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      e.open_baseSet.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : M → ℝ) ⊆ e.baseSet := by
    intro y hy
    by_contra hout
    have he : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  let σ : (y : M) → B.Fiber y := fun y => b y • actualFrameFirstVector B e y
  have hσ : ContMDiff (𝓡 4) IF ∞
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model B.Fiber)) :=
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn
      e.open_baseSet hbsupp (actualFrameFirstVector_contMDiffOn B e)
  let U : TopologicalSpace.Opens M :=
    ⟨{y | 0 < ‖σ y‖ ^ 2},
      isOpen_lt continuous_const (B.normSquare_smooth.comp hσ).continuous⟩
  have hU : ∀ q : U, σ q.val ≠ 0 := by
    intro q hz
    have hp := q.property
    change 0 < ‖σ q.val‖ ^ 2 at hp
    simpa [hz] using hp
  have hone : ∀ᶠ y in 𝓝 x, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  have hxU : x ∈ U := by
    change 0 < ‖σ x‖ ^ 2
    dsimp only [σ]
    rw [hone.self_of_nhds, one_smul]
    exact sq_pos_of_pos (norm_pos_iff.mpr (actualFrameFirstVector_ne_zero B e x hx))
  apply (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hxU⟩)).mp
  have h := actualNativeSectionMatrix_contMDiffAt B σ hσ U hU e ⟨x, hxU⟩ hx
  apply h.congr_of_eventuallyEq
  have hbU : ∀ᶠ q : U in 𝓝 (⟨x, hxU⟩ : U), b q.val = 1 :=
    (continuous_subtype_val.tendsto (⟨x, hxU⟩ : U)).eventually hone
  filter_upwards [hbU] with q hq
  apply ContinuousLinearMap.ext
  intro v
  simp only [actualCanonicalFrameMatrix, actualCanonicalFrameUnit,
    actualNativeSectionMatrix, actualNativeSectionWeight, σ, hq, one_smul]

theorem actualCanonicalFrameMap_total_smoothOn :
    ContMDiffOn IF IF ∞
      (fun z : M × SU2Model =>
        (TotalSpace.mk' SU2Model z.1 (actualCanonicalFrameMap B e z.1 z.2) :
          TotalSpace SU2Model B.Fiber)) (Prod.fst ⁻¹' e.baseSet) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  have hC := actualCanonicalFrameMatrix_smoothAt B e z.1 hz
  have hinvert := actualCanonicalFrameMatrix_isInvertible B e z.1 hz
  have hi := hinvert.contDiffAt_map_inverse.contMDiffAt.comp z.1 hC
  have hcoord := (hi.comp z
    (contMDiffAt_fst : ContMDiffAt IF (𝓡 4) ∞ (Prod.fst : M × SU2Model → M) z)).clm_apply
      (contMDiffAt_snd : ContMDiffAt IF 𝓘(ℝ, SU2Model) ∞
        (Prod.snd : M × SU2Model → SU2Model) z)
  apply (e.contMDiffAt_iff (IM := IF) (IB := 𝓡 4) (n := ∞)
    (f := fun r : M × SU2Model =>
      (TotalSpace.mk' SU2Model r.1 (actualCanonicalFrameMap B e r.1 r.2) :
        TotalSpace SU2Model B.Fiber))
    (x₀ := z) (e.mem_source.mpr hz)).mpr
  refine ⟨contMDiffAt_fst, ?_⟩
  apply hcoord.congr_of_eventuallyEq
  have hE : ∀ᶠ r : M × SU2Model in 𝓝 z, r.1 ∈ e.baseSet :=
    (e.open_baseSet.preimage continuous_fst).mem_nhds hz
  filter_upwards [hE] with r hr
  change (e (TotalSpace.mk' SU2Model r.1 (actualCanonicalFrameMap B e r.1 r.2))).2 =
    (actualCanonicalFrameMatrix B e r.1).inverse r.2
  rw [actualCanonicalFrameMap_apply B e r.1 hr r.2]
  exact (actualCanonicalFrameMatrix_inverse_apply B e r.1 hr r.2).symm

end OriginalFrame

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- Bind exactly the existing canonical product topology for the actual
ambient source, as in the original frame regularity construction. -/
local instance actualCanonicalAmbientProductTopology : TopologicalSpace (Ambient d × SU2Model) :=
  @instTopologicalSpaceProd (Ambient d) SU2Model inferInstance inferInstance

theorem actualCanonicalOuterFrameMap_smoothOn :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.AmbientFiber)
    ContMDiffOn IF IF ∞
      (fun z : Ambient d × SU2Model =>
        (TotalSpace.mk' SU2Model z.1 (actualCanonicalFrameMap E.bundle E.outer z.1 z.2) :
          TotalSpace SU2Model E.AmbientFiber)) (Prod.fst ⁻¹' E.outer.baseSet) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact actualCanonicalFrameMap_total_smoothOn E.bundle E.outer

theorem actualCanonicalInnerFrameMap_smoothOn :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.AmbientFiber)
    ContMDiffOn IF IF ∞
      (fun z : Ambient d × SU2Model =>
        (TotalSpace.mk' SU2Model z.1 (actualCanonicalFrameMap E.bundle E.inner z.1 z.2) :
          TotalSpace SU2Model E.AmbientFiber)) (Prod.fst ⁻¹' E.inner.baseSet) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact actualCanonicalFrameMap_total_smoothOn E.bundle E.inner

theorem actualCanonicalOuterFrameMap_originalEnd (p : UnitS3 × EndTime) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualCanonicalFrameMap E.bundle E.outer (outerEnd d p) v =
      E.outer.symmL ℂ (outerEnd d p) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualCanonicalFrameMap_apply E.bundle E.outer (outerEnd d p)
    (E.outer_end ⟨p, rfl⟩) v]
  exact actualCanonicalOuterFrame_originalEnd G E p v

theorem actualCanonicalInnerFrameMap_originalEnd (p : UnitS3 × EndTime) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualCanonicalFrameMap E.bundle E.inner (innerEndMap d p) v =
      E.inner.symmL ℂ (innerEndMap d p) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualCanonicalFrameMap_apply E.bundle E.inner (innerEndMap d p)
    (E.inner_end ⟨p, rfl⟩) v]
  exact actualCanonicalInnerFrame_originalEnd G E p v

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrameRegularity
end
end

/- BEGIN EXACT BODY 4: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientLocalConnection -/
section

/-!
Actual local covariant derivative in the canonical normalization of the
original given frame. It is constructed on that same original baseSet from
the literal frame inverse, and differentiates no separately chosen frame.
The original determinant and physical total-space topology are retained.

The local native laws, C-infinity regularity and parallelism of the actual
canonical frame are outputs. A global patched reference, SU(2) compatibility
of that patch, a uniform compact collar and relative characteristic numbers
remain separate obligations. This module changes no original predicate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame
open KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrame
open KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrameRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility
open KnotHolonomy.ContractRevision20261027

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientLocalConnection
universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
variable (B : NativeSU2Bundle.{u} M)
variable (e : Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The literal determinant-coordinate inverse of the same normalized frame. -/
def actualCanonicalCoordinatesMap (x : M) : B.Fiber x →L[ℂ] SU2Model :=
  actualNativeDeterminantCoordinates B x (actualCanonicalFrameUnit B e x)

theorem actualCanonicalCoordinatesMap_frameMap (x : M) (hx : x ∈ e.baseSet)
    (v : SU2Model) :
    actualCanonicalCoordinatesMap B e x (actualCanonicalFrameMap B e x v) = v := by
  rw [actualCanonicalFrameMap_apply B e x hx v]
  exact (actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
    (actualCanonicalFrameUnit_norm B e x hx)).apply_symm_apply v

theorem actualCanonicalFrameMap_coordinatesMap (x : M) (hx : x ∈ e.baseSet)
    (v : B.Fiber x) :
    actualCanonicalFrameMap B e x (actualCanonicalCoordinatesMap B e x v) = v := by
  rw [actualCanonicalFrameMap_apply B e x hx]
  exact (actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
    (actualCanonicalFrameUnit_norm B e x hx)).symm_apply_apply v

theorem actualCanonicalCoordinatesMap_inner (x : M) (hx : x ∈ e.baseSet)
    (v w : B.Fiber x) :
    inner ℂ (actualCanonicalCoordinatesMap B e x v)
      (actualCanonicalCoordinatesMap B e x w) = inner ℂ v w :=
  (actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
    (actualCanonicalFrameUnit_norm B e x hx)).inner_map_map v w

theorem actualCanonicalCoordinatesMap_determinant (x : M) (hx : x ∈ e.baseSet)
    (v w : B.Fiber x) :
    modelDeterminant (actualCanonicalCoordinatesMap B e x v)
      (actualCanonicalCoordinatesMap B e x w) = B.determinant x ![v, w] := by
  have h := actualCanonicalFrame_determinant B e x hx
    (actualCanonicalCoordinatesMap B e x v) (actualCanonicalCoordinatesMap B e x w)
  rw [modelDeterminant_apply]
  have hv : actualCanonicalFrame B e x hx (actualCanonicalCoordinatesMap B e x v) = v := by
    exact (actualCanonicalFrameMap_apply B e x hx _).symm.trans
      (actualCanonicalFrameMap_coordinatesMap B e x hx v)
  have hw : actualCanonicalFrame B e x hx (actualCanonicalCoordinatesMap B e x w) = w := by
    exact (actualCanonicalFrameMap_apply B e x hx _).symm.trans
      (actualCanonicalFrameMap_coordinatesMap B e x hx w)
  simpa only [hv, hw] using h.symm

/-- Coefficients of the actual section in the canonical original frame. -/
def actualCanonicalCoefficientSection (σ : (x : M) → B.Fiber x) (x : M) : SU2Model :=
  actualCanonicalCoordinatesMap B e x (σ x)

theorem actualCanonicalCoefficientSection_eq_matrix
    (σ : (x : M) → B.Fiber x) (x : M) (hx : x ∈ e.baseSet) :
    actualCanonicalCoefficientSection B e σ x = actualCanonicalFrameMatrix B e x
      (e (TotalSpace.mk' SU2Model x (σ x))).2 := by
  change actualCanonicalCoordinatesMap B e x (σ x) =
    actualCanonicalCoordinatesMap B e x
      (e.symmL ℂ x (e (TotalSpace.mk' SU2Model x (σ x))).2)
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hx (σ x),
    e.symmL_continuousLinearMapAt hx (σ x)]

theorem actualCanonicalCoefficientSection_mdifferentiableAt
    (σ : (x : M) → B.Fiber x) (x : M) (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model B.Fiber)) x) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (actualCanonicalCoefficientSection B e σ) x := by
  have hc := (e.mdifferentiableAt_section_iff (𝓡 4) σ hx).mp hσ
  have hA := (actualCanonicalFrameMatrix_smoothAt B e x hx).mdifferentiableAt (by simp)
  apply (hA.clm_apply hc).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact actualCanonicalCoefficientSection_eq_matrix B e σ y hy

theorem actualCanonicalCoefficientSection_smoothOn (σ : (x : M) → B.Fiber x)
    (hσ : ContMDiffOn (𝓡 4) IF ∞
      (fun x => (TotalSpace.mk' SU2Model x (σ x) : TotalSpace SU2Model B.Fiber)) e.baseSet) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (actualCanonicalCoefficientSection B e σ) e.baseSet := by
  intro x hx
  have hσat := (hσ x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)
  have hc := ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model B.Fiber))
    (x₀ := x) (e.mem_source.mpr hx)).mp hσat).2
  apply ContMDiffAt.contMDiffWithinAt
  apply ((actualCanonicalFrameMatrix_smoothAt B e x hx).clm_apply hc).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact actualCanonicalCoefficientSection_eq_matrix B e σ y hy

/-- Differentiate the actual canonical coefficients and return to the SAME
physical fiber. This is a constructed operator, not a reference hypothesis. -/
def actualCanonicalLocalConnection (σ : (x : M) → B.Fiber x) (x : M) :
    TangentSpace (𝓡 4) x →L[ℝ] B.Fiber x :=
  ((actualCanonicalFrameMap B e x).restrictScalars ℝ).comp
    (mvfderiv (𝓡 4) (actualCanonicalCoefficientSection B e σ) x)

theorem actualCanonicalLocalConnection_laws :
    IsCovariantDerivativeOn SU2Model (actualCanonicalLocalConnection B e) e.baseSet where
  add := by
    intro σ τ x hσ hτ hx
    have heq : actualCanonicalCoefficientSection B e (σ + τ) =
        actualCanonicalCoefficientSection B e σ + actualCanonicalCoefficientSection B e τ := by
      funext y
      exact map_add (actualCanonicalCoordinatesMap B e y) (σ y) (τ y)
    simp only [actualCanonicalLocalConnection, heq,
      mvfderiv_add (actualCanonicalCoefficientSection_mdifferentiableAt B e σ x hx hσ)
        (actualCanonicalCoefficientSection_mdifferentiableAt B e τ x hx hτ),
      ContinuousLinearMap.comp_add]
  leibniz := by
    intro σ g x hσ hg hx
    have heq : actualCanonicalCoefficientSection B e (g • σ) =
        g • actualCanonicalCoefficientSection B e σ := by
      funext y
      exact map_smul ((actualCanonicalCoordinatesMap B e y).restrictScalars ℝ) (g y) (σ y)
    simp only [actualCanonicalLocalConnection, heq,
      mvfderiv_smul hg (actualCanonicalCoefficientSection_mdifferentiableAt B e σ x hx hσ)]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    change g x • actualCanonicalFrameMap B e x
        (mvfderiv (𝓡 4) (actualCanonicalCoefficientSection B e σ) x v) +
      (mvfderiv (𝓡 4) g x v) •
        actualCanonicalFrameMap B e x (actualCanonicalCoefficientSection B e σ x) =
      g x • actualCanonicalFrameMap B e x
        (mvfderiv (𝓡 4) (actualCanonicalCoefficientSection B e σ) x v) +
      (mvfderiv (𝓡 4) g x v) • σ x
    rw [show actualCanonicalFrameMap B e x (actualCanonicalCoefficientSection B e σ x) =
      σ x from actualCanonicalFrameMap_coordinatesMap B e x hx (σ x)]

theorem actualCanonicalLocalConnection_smooth :
    ContMDiffCovariantDerivativeOn SU2Model ∞ (actualCanonicalLocalConnection B e) e.baseSet := by
  refine ⟨?_⟩
  intro σ hσ
  have hc := actualCanonicalCoefficientSection_smoothOn B e σ (by simpa using hσ)
  have hd := KnotHolonomy.Dots.Development.FlatCorrespondence.native_mvfderiv_evaluation_contMDiffOn
    (𝓡 4) e.baseSet e.open_baseSet (actualCanonicalCoefficientSection B e σ) hc
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun z : TangentBundle (𝓡 4) M => z.proj) := Bundle.contMDiff_proj (TangentSpace (𝓡 4))
  have hs := (actualCanonicalFrameMap_total_smoothOn B e).comp
    (hp.contMDiffOn.prodMk hd) (fun z hz => hz)
  apply NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation
    e.baseSet e.open_baseSet (actualCanonicalLocalConnection B e σ)
  exact hs

theorem actualCanonicalLocalConnection_parallel (x : M) (hx : x ∈ e.baseSet)
    (v : SU2Model) :
    actualCanonicalLocalConnection B e (fun y => actualCanonicalFrameMap B e y v) x = 0 := by
  have hg : actualCanonicalCoefficientSection B e
      (fun y => actualCanonicalFrameMap B e y v) =ᶠ[𝓝 x] (fun _ : M => v) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact actualCanonicalCoordinatesMap_frameMap B e y hy v
  have hd := actual_mvfderiv_congr hg
  simp only [actualCanonicalLocalConnection, hd, mvfderiv_const,
    ContinuousLinearMap.comp_zero]

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientLocalConnection
end
end

/- BEGIN EXACT BODY 5: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientLocalCompatibility -/
section

/-!
The local connection already constructed in the canonical original frame is
complex-linear in the connection sense and preserves the SAME original
Hermitian metric and normalized determinant. The original tangent vectors
and global/local section meanings are retained. Compatibility is proved from
the actual frame; it is not a new E-side assumption or a replacement bundle.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndFrameRegularity
open KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientLocalConnection
open KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientLocalCompatibility
universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
variable (B : NativeSU2Bundle.{u} M)
variable (e : Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

theorem actualCanonicalCoordinatesMap_localConnection (x : M) (hx : x ∈ e.baseSet)
    (σ : (y : M) → B.Fiber y) (v : TangentSpace (𝓡 4) x) :
    actualCanonicalCoordinatesMap B e x (actualCanonicalLocalConnection B e σ x v) =
      mvfderiv (𝓡 4) (actualCanonicalCoefficientSection B e σ) x v :=
  actualCanonicalCoordinatesMap_frameMap B e x hx _

theorem actualCanonicalLocalConnection_complexLeibniz (x : M) (hx : x ∈ e.baseSet)
    (f : M → ℂ) (σ : (y : M) → B.Fiber y)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f x)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model B.Fiber)) x)
    (v : TangentSpace (𝓡 4) x) :
    actualCanonicalLocalConnection B e (fun y => f y • σ y) x v =
      f x • actualCanonicalLocalConnection B e σ x v + (mvfderiv (𝓡 4) f x v) • σ x := by
  have heq : actualCanonicalCoefficientSection B e (fun y => f y • σ y) =
      fun y => f y • actualCanonicalCoefficientSection B e σ y := by
    funext y
    exact map_smul (actualCanonicalCoordinatesMap B e y) (f y) (σ y)
  have hd := actual_mvfderiv_bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    f (actualCanonicalCoefficientSection B e σ) x hf
    (actualCanonicalCoefficientSection_mdifferentiableAt B e σ x hx hσ) v
  simp only [ContinuousLinearMap.lsmul_apply] at hd
  change actualCanonicalFrameMap B e x
    (mvfderiv (𝓡 4) (actualCanonicalCoefficientSection B e (fun y => f y • σ y)) x v) = _
  rw [heq, hd, map_add, map_smul, map_smul]
  rw [show actualCanonicalFrameMap B e x (actualCanonicalCoefficientSection B e σ x) = σ x from
    actualCanonicalFrameMap_coordinatesMap B e x hx (σ x)]
  rfl

theorem actualCanonicalLocalConnection_hermitian (x : M) (hx : x ∈ e.baseSet)
    (σ τ : (y : M) → B.Fiber y)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model B.Fiber)) x)
    (hτ : MDifferentiableAt (𝓡 4) IF
      (fun y => (TotalSpace.mk' SU2Model y (τ y) : TotalSpace SU2Model B.Fiber)) x)
    (v : TangentSpace (𝓡 4) x) :
    mvfderiv (𝓡 4) (fun y => inner ℂ (σ y) (τ y)) x v =
      inner ℂ (actualCanonicalLocalConnection B e σ x v) (τ x) +
        inner ℂ (σ x) (actualCanonicalLocalConnection B e τ x v) := by
  have heq : (fun y => inner ℂ (σ y) (τ y)) =ᶠ[𝓝 x]
      (fun y => modelHermitian (actualCanonicalCoefficientSection B e σ y)
        (actualCanonicalCoefficientSection B e τ y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact ((modelHermitian_apply _ _).trans
      (actualCanonicalCoordinatesMap_inner B e y hy (σ y) (τ y))).symm
  rw [actual_mvfderiv_congr heq]
  have hd := actual_mvfderiv_bilinear modelHermitian
    (actualCanonicalCoefficientSection B e σ) (actualCanonicalCoefficientSection B e τ) x
    (actualCanonicalCoefficientSection_mdifferentiableAt B e σ x hx hσ)
    (actualCanonicalCoefficientSection_mdifferentiableAt B e τ x hx hτ) v
  rw [hd]
  rw [← actualCanonicalCoordinatesMap_inner B e x hx (actualCanonicalLocalConnection B e σ x v) (τ x),
    ← actualCanonicalCoordinatesMap_inner B e x hx (σ x) (actualCanonicalLocalConnection B e τ x v),
    actualCanonicalCoordinatesMap_localConnection B e x hx σ v,
    actualCanonicalCoordinatesMap_localConnection B e x hx τ v]
  simp only [modelHermitian_apply, actualCanonicalCoefficientSection]
  exact add_comm _ _

theorem actualCanonicalLocalConnection_determinant (x : M) (hx : x ∈ e.baseSet)
    (σ τ : (y : M) → B.Fiber y)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model B.Fiber)) x)
    (hτ : MDifferentiableAt (𝓡 4) IF
      (fun y => (TotalSpace.mk' SU2Model y (τ y) : TotalSpace SU2Model B.Fiber)) x)
    (v : TangentSpace (𝓡 4) x) :
    mvfderiv (𝓡 4) (fun y => B.determinant y ![σ y, τ y]) x v =
      B.determinant x ![actualCanonicalLocalConnection B e σ x v, τ x] +
        B.determinant x ![σ x, actualCanonicalLocalConnection B e τ x v] := by
  have heq : (fun y => B.determinant y ![σ y, τ y]) =ᶠ[𝓝 x]
      (fun y => modelDeterminant (actualCanonicalCoefficientSection B e σ y)
        (actualCanonicalCoefficientSection B e τ y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact (actualCanonicalCoordinatesMap_determinant B e y hy (σ y) (τ y)).symm
  rw [actual_mvfderiv_congr heq]
  rw [actual_mvfderiv_bilinear modelDeterminant
    (actualCanonicalCoefficientSection B e σ) (actualCanonicalCoefficientSection B e τ) x
    (actualCanonicalCoefficientSection_mdifferentiableAt B e σ x hx hσ)
    (actualCanonicalCoefficientSection_mdifferentiableAt B e τ x hx hτ) v]
  rw [← actualCanonicalCoordinatesMap_determinant B e x hx (actualCanonicalLocalConnection B e σ x v) (τ x),
    ← actualCanonicalCoordinatesMap_determinant B e x hx (σ x) (actualCanonicalLocalConnection B e τ x v),
    actualCanonicalCoordinatesMap_localConnection B e x hx σ v,
    actualCanonicalCoordinatesMap_localConnection B e x hx τ v]
  exact add_comm _ _

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientLocalCompatibility
end
end

/- BEGIN EXACT BODY 6: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientReferenceCutoff -/
section

/-!
Actual cutoff data for the two ORIGINAL end charts of arbitrary supplied E.
The support is inside the corresponding original frame baseSet and original
seam. The cutoff is exactly one on the whole original end, including zero,
and on a common positive-width compact collar. The latter width is supplied
from the actual compact sphere at collar time zero by the tube lemma.

These are concrete inputs for a connection patch on the SAME E. No frame
unitarity on the compact side, desired reference, or new collar is assumed.
The original reference predicate and all characteristic numbers are unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamSurfacePreimage
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientReferenceCutoff
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- Exactly the baseSet of the corresponding original supplied chart. -/
def actualCanonicalEndFrameDomain (side : Bool) : Set (Ambient d) := by
  letI := G.ambientCharts
  exact match side with
    | false => E.inner.baseSet
    | true => E.outer.baseSet

theorem actualCanonicalEndFrameDomain_isOpen (side : Bool) :
    IsOpen (actualCanonicalEndFrameDomain G E side) := by
  letI := G.ambientCharts
  cases side
  · exact E.inner.open_baseSet
  · exact E.outer.open_baseSet

theorem actualCanonicalEndFrameDomain_contains_originalEnd (side : Bool) :
    originalClosedEnd d side ⊆ actualCanonicalEndFrameDomain G E side := by
  letI := G.ambientCharts
  rw [originalClosedEnd_eq_range]
  rintro x ⟨p, rfl⟩
  cases side
  · exact E.inner_end ⟨p, rfl⟩
  · exact E.outer_end ⟨p, rfl⟩

private theorem compactCollar_time_zero_mem_originalEnd (side : Bool) (s : UnitS3) :
    ambientCore d (originalCollarMap d side (s, globalCollarTimeZero d)) ∈
      originalClosedEnd d side := by
  change attachCollapse (AmbientBoundary d)
    (core (AmbientBoundary d) (originalCollarMap d side (s, globalCollarTimeZero d))) ∈
      range (fun z : UnitS3 => (originalEndBoundary d side z).val)
  rw [attachCollapse_core]
  exact ⟨s, by cases side <;> rfl⟩

/-- Data are outputs of the actual cutoff construction on the fixed E. -/
structure ActualCanonicalReferenceEndCutoffData (side : Bool) where
  toFun : Ambient d → ℝ
  smooth : letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ toFun
  bounds : ∀ x, toFun x ∈ Icc (0 : ℝ) 1
  support : tsupport toFun ⊆ actualCanonicalEndFrameDomain G E side ∩
    (originalSeamOpen G side : Set (Ambient d))
  originalEnd : ∀ p : UnitS3 × EndTime, toFun (originalEndWithZero d side p) = 1
  radius : ℝ
  radius_pos : 0 < radius
  compact : ∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < radius →
    toFun (ambientCore d (originalCollarMap d side p)) = 1

theorem exists_actualCanonicalReferenceEndCutoffData (side : Bool) :
    Nonempty (ActualCanonicalReferenceEndCutoffData G E side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  let U := actualCanonicalEndFrameDomain G E side ∩
    (originalSeamOpen G side : Set (Ambient d))
  have hU : IsOpen U :=
    (actualCanonicalEndFrameDomain_isOpen G E side).inter (originalSeamOpen G side).isOpen
  have hAU : originalClosedEnd d side ⊆ U := fun x hx =>
    ⟨actualCanonicalEndFrameDomain_contains_originalEnd G E side hx,
      originalClosedEnd_subset_seam G side hx⟩
  have hdis : Disjoint Uᶜ (originalClosedEnd d side) :=
    Set.disjoint_left.mpr (fun x hx hA => hx (hAU hA))
  obtain ⟨b, hbzero, hbone, hbound⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl (originalClosedEnd_isClosed d side) hdis (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : Ambient d → ℝ) ⊆ U := by
    intro x hx
    by_contra hout
    have he : (b : Ambient d → ℝ) =ᶠ[𝓝 x] (0 : Ambient d → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx
  let g : UnitS3 × CollarTime (globalCollarWidth d) → Ambient d :=
    fun p => ambientCore d (originalCollarMap d side p)
  have hg : Continuous g := by
    cases side
    · exact G.ambientCore_smooth.continuous.comp (globalInnerCollar_smooth d).continuous
    · exact G.ambientCore_smooth.continuous.comp (globalOuterCollar_smooth d).continuous
  have hnear : originalClosedEnd d side ⊆ interior {x | b x = 1} := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr
      (hbone.filter_mono (nhds_le_nhdsSet hx))
  have hzero : (univ : Set UnitS3) ×ˢ {globalCollarTimeZero d} ⊆
      g ⁻¹' interior {x | b x = 1} := by
    rintro ⟨s, t⟩ ⟨_, ht⟩
    rcases Set.mem_singleton_iff.mp ht with rfl
    exact hnear (compactCollar_time_zero_mem_originalEnd side s)
  obtain ⟨V, T, _, hT, hVall, hTzero, hVT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (isOpen_interior.preimage hg) hzero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hT.mem_nhds (hTzero (Set.mem_singleton (globalCollarTimeZero d))))
  have hcompact : ∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
      b (g p) = 1 := by
    intro p hp
    have hdist : dist p.2 (globalCollarTimeZero d) < r := by
      change dist (p.2 : ℝ) (0 : ℝ) < r
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg p.2.property.1] using hp
    have hp' : g p ∈ interior {x : Ambient d | b x = 1} :=
      hVT ⟨hVall (Set.mem_univ p.1), hball hdist⟩
    exact (interior_subset : interior {x : Ambient d | b x = 1} ⊆
      {x : Ambient d | b x = 1}) hp'
  refine ⟨{
    toFun := b
    smooth := b.contMDiff
    bounds := hbound
    support := hbsupp
    originalEnd := ?_
    radius := r
    radius_pos := hr
    compact := hcompact
  }⟩
  intro p
  apply hbone.self_of_nhdsSet
  rw [originalClosedEnd_eq_range]
  exact ⟨p, rfl⟩

/-- Chosen from the proved construction, with no new E-side hypothesis. -/
def actualCanonicalReferenceEndCutoffData (side : Bool) :
    ActualCanonicalReferenceEndCutoffData G E side :=
  Classical.choice (exists_actualCanonicalReferenceEndCutoffData G E side)

def actualCanonicalReferenceEndCutoff (side : Bool) : Ambient d → ℝ :=
  (actualCanonicalReferenceEndCutoffData G E side).toFun

def actualCanonicalReferenceCommonWidth : ℝ :=
  min (actualCanonicalReferenceEndCutoffData G E false).radius
    (actualCanonicalReferenceEndCutoffData G E true).radius

theorem actualCanonicalReferenceCommonWidth_pos : 0 < actualCanonicalReferenceCommonWidth G E :=
  lt_min (actualCanonicalReferenceEndCutoffData G E false).radius_pos
    (actualCanonicalReferenceEndCutoffData G E true).radius_pos

theorem actualCanonicalReferenceEndCutoff_smooth (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (actualCanonicalReferenceEndCutoff G E side) :=
  (actualCanonicalReferenceEndCutoffData G E side).smooth

theorem actualCanonicalReferenceEndCutoff_compact (side : Bool)
    (p : UnitS3 × CollarTime (globalCollarWidth d))
    (hp : p.2.val < actualCanonicalReferenceCommonWidth G E) :
    actualCanonicalReferenceEndCutoff G E side
        (ambientCore d (originalCollarMap d side p)) = 1 ∧
      ambientCore d (originalCollarMap d side p) ∈ actualCanonicalEndFrameDomain G E side := by
  have hle : actualCanonicalReferenceCommonWidth G E ≤
      (actualCanonicalReferenceEndCutoffData G E side).radius := by
    cases side
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hone := (actualCanonicalReferenceEndCutoffData G E side).compact p (hp.trans_le hle)
  refine ⟨hone, ?_⟩
  apply ((actualCanonicalReferenceEndCutoffData G E side).support ?_).1
  apply subset_tsupport
  change (actualCanonicalReferenceEndCutoffData G E side).toFun
    (ambientCore d (originalCollarMap d side p)) ≠ 0
  rw [hone]
  exact one_ne_zero

theorem actualCanonicalReferenceEndCutoff_originalEnd (side : Bool)
    (p : UnitS3 × EndTime) :
    actualCanonicalReferenceEndCutoff G E side (originalEndWithZero d side p) = 1 :=
  (actualCanonicalReferenceEndCutoffData G E side).originalEnd p

theorem actualCanonicalReferenceEndCutoff_support_disjoint :
    Disjoint (tsupport (actualCanonicalReferenceEndCutoff G E false))
      (tsupport (actualCanonicalReferenceEndCutoff G E true)) := by
  apply Set.disjoint_left.mpr
  intro x hi ho
  exact Set.disjoint_left.mp (originalSeam_ranges_disjoint d)
    ((actualCanonicalReferenceEndCutoffData G E true).support ho).2
    ((actualCanonicalReferenceEndCutoffData G E false).support hi).2

theorem actualCanonicalReferenceEndCutoff_sum_le_one (x : Ambient d) :
    actualCanonicalReferenceEndCutoff G E true x +
      actualCanonicalReferenceEndCutoff G E false x ≤ 1 := by
  by_cases ho : actualCanonicalReferenceEndCutoff G E true x = 0
  · rw [ho, zero_add]
    change (actualCanonicalReferenceEndCutoffData G E false).toFun x ≤ (1 : ℝ)
    exact ((actualCanonicalReferenceEndCutoffData G E false).bounds x).2
  · have hts : x ∈ tsupport (actualCanonicalReferenceEndCutoff G E true) := subset_tsupport _ ho
    have hi : actualCanonicalReferenceEndCutoff G E false x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h =>
        Set.disjoint_left.mp (actualCanonicalReferenceEndCutoff_support_disjoint G E) h hts)
    rw [hi, add_zero]
    exact ((actualCanonicalReferenceEndCutoffData G E true).bounds x).2

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientReferenceCutoff
end
end

/- BEGIN EXACT BODY 7: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientGlobalReference -/
section

/-!
An actual global smooth connection on the SAME arbitrary original E. Its three
weights and all three local operators are constructed: the original compatible
seed, and the canonical normalizations of the two supplied original frames.
The exact original end charts, whole nonnegative ends, and one common positive
compact-collar width are retained. No original framed-reference predicate is
changed, and no characteristic integral or original raw-frame parallelism on
the compact side is asserted by this file.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027
open NativeActualCanonicalAmbientEndFrameRegularity
open NativeActualCanonicalAmbientLocalConnection
open NativeActualCanonicalAmbientLocalCompatibility
open NativeActualCanonicalAmbientReferenceCutoff

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientGlobalReference
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)


/-- The third weight is exactly the remaining nonnegative mass. -/
def actualCanonicalReferenceWeight (i : Fin 3) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  C^∞⟮𝓡 4, Ambient d; 𝓘(ℝ), ℝ⟯ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact ![⟨fun x => 1 - actualCanonicalReferenceEndCutoff G E false x -
        actualCanonicalReferenceEndCutoff G E true x,
      (contMDiff_const.sub (actualCanonicalReferenceEndCutoff_smooth G E false)).sub
        (actualCanonicalReferenceEndCutoff_smooth G E true)⟩,
    ⟨actualCanonicalReferenceEndCutoff G E false,
      actualCanonicalReferenceEndCutoff_smooth G E false⟩,
    ⟨actualCanonicalReferenceEndCutoff G E true,
      actualCanonicalReferenceEndCutoff_smooth G E true⟩] i

theorem actualCanonicalReferenceWeight_sum (x : Ambient d) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  (∑ i : Fin 3, actualCanonicalReferenceWeight G E i x) = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  simp only [actualCanonicalReferenceWeight, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  change (1 - actualCanonicalReferenceEndCutoff G E false x -
    actualCanonicalReferenceEndCutoff G E true x) +
    (actualCanonicalReferenceEndCutoff G E false x +
      actualCanonicalReferenceEndCutoff G E true x) = 1
  ring

def actualCanonicalReferencePartition :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  SmoothPartitionOfUnity (Fin 3) (𝓡 4) (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact {
    toFun := actualCanonicalReferenceWeight G E
    locallyFinite' := locallyFinite_of_finite _
    nonneg' := by
      intro i x
      fin_cases i
      · change 0 ≤ 1 - actualCanonicalReferenceEndCutoff G E false x -
          actualCanonicalReferenceEndCutoff G E true x
        have h := actualCanonicalReferenceEndCutoff_sum_le_one G E x
        linarith
      · change 0 ≤ (actualCanonicalReferenceEndCutoffData G E false).toFun x
        exact ((actualCanonicalReferenceEndCutoffData G E false).bounds x).1
      · change 0 ≤ (actualCanonicalReferenceEndCutoffData G E true).toFun x
        exact ((actualCanonicalReferenceEndCutoffData G E true).bounds x).1
    sum_eq_one' := by
      intro x hx
      rw [finsum_eq_sum_of_fintype]
      exact actualCanonicalReferenceWeight_sum G E x
    sum_le_one' := by
      intro x
      simpa only [finsum_eq_sum_of_fintype] using
        (actualCanonicalReferenceWeight_sum G E x).le
  }

def actualCanonicalReferenceDomains :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  Fin 3 → Set (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact ![univ, actualCanonicalEndFrameDomain G E false, actualCanonicalEndFrameDomain G E true]

theorem actualCanonicalReferenceDomains_isOpen (i : Fin 3) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  IsOpen (actualCanonicalReferenceDomains G E i) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  fin_cases i
  · exact isOpen_univ
  · exact actualCanonicalEndFrameDomain_isOpen G E false
  · exact actualCanonicalEndFrameDomain_isOpen G E true

theorem actualCanonicalReferencePartition_subordinate :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  (actualCanonicalReferencePartition G E).IsSubordinate (actualCanonicalReferenceDomains G E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro i
  fin_cases i
  · exact subset_univ _
  · exact fun x hx => ((actualCanonicalReferenceEndCutoffData G E false).support hx).1
  · exact fun x hx => ((actualCanonicalReferenceEndCutoffData G E true).support hx).1

/-- The original seed and both genuinely constructed canonical local operators. -/
def actualCanonicalReferenceOperators (i : Fin 3)
    (σ : (x : Ambient d) → E.AmbientFiber x) (x : Ambient d) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  TangentSpace (𝓡 4) x →L[ℝ] E.AmbientFiber x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact ![(NativeActualUnitaryLocalConnection.globalConnection E.bundle σ x),
    actualCanonicalLocalConnection E.bundle E.inner σ x,
    actualCanonicalLocalConnection E.bundle E.outer σ x] i

theorem actualCanonicalReferenceOperators_laws (i : Fin 3) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  IsCovariantDerivativeOn SU2Model (actualCanonicalReferenceOperators G E i)
      (actualCanonicalReferenceDomains G E i) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  fin_cases i
  · exact (NativeActualUnitaryLocalConnection.globalConnection E.bundle).isCovariantDerivativeOnUniv
  · exact actualCanonicalLocalConnection_laws E.bundle E.inner
  · exact actualCanonicalLocalConnection_laws E.bundle E.outer

theorem actualCanonicalReferenceOperators_smooth (i : Fin 3) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  ContMDiffCovariantDerivativeOn SU2Model ∞ (actualCanonicalReferenceOperators G E i)
      (actualCanonicalReferenceDomains G E i) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  fin_cases i
  · exact (NativeActualUnitaryLocalConnection.globalConnection_smooth E.bundle).contMDiff
  · exact actualCanonicalLocalConnection_smooth E.bundle E.inner
  · exact actualCanonicalLocalConnection_smooth E.bundle E.outer

/-- SAME native connection carrier on the SAME supplied original bundle. -/
def actualGlobalCanonicalReference :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  ASDReference.AmbientConnection E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact NativeSmoothConnectionGluing.connection (actualCanonicalReferencePartition G E)
    (actualCanonicalReferenceDomains G E) (actualCanonicalReferencePartition_subordinate G E)
    (actualCanonicalReferenceOperators G E) (actualCanonicalReferenceOperators_laws G E)

theorem actualGlobalCanonicalReference_smooth :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  CovariantDerivative.ContMDiffCovariantDerivative (actualGlobalCanonicalReference G E) ∞ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact NativeSmoothConnectionGluing.connection_smooth (actualCanonicalReferencePartition G E)
    (actualCanonicalReferenceDomains G E) (actualCanonicalReferencePartition_subordinate G E)
    (actualCanonicalReferenceOperators G E) (actualCanonicalReferenceOperators_laws G E)
    (actualCanonicalReferenceDomains_isOpen G E) (actualCanonicalReferenceOperators_smooth G E)

theorem actualGlobalCanonicalReference_apply
    (σ : (x : Ambient d) → E.AmbientFiber x) (x : Ambient d) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  actualGlobalCanonicalReference G E σ x =
      (1 - actualCanonicalReferenceEndCutoff G E false x -
        actualCanonicalReferenceEndCutoff G E true x) •
        NativeActualUnitaryLocalConnection.globalConnection E.bundle σ x +
      actualCanonicalReferenceEndCutoff G E false x •
        actualCanonicalLocalConnection E.bundle E.inner σ x +
      actualCanonicalReferenceEndCutoff G E true x •
        actualCanonicalLocalConnection E.bundle E.outer σ x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  rw [actualGlobalCanonicalReference, NativeSmoothConnectionGluing.connection_apply_finsum,
    finsum_eq_sum_of_fintype]
  simp only [actualCanonicalReferencePartition, actualCanonicalReferenceWeight,
    actualCanonicalReferenceOperators, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  exact (add_assoc _ _ _).symm

theorem actualGlobalCanonicalReference_apply_finsupport
    (σ : (x : Ambient d) → E.AmbientFiber x) (x : Ambient d) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  ∀ v : TangentSpace (𝓡 4) x,
    actualGlobalCanonicalReference G E σ x v =
      ∑ i ∈ (actualCanonicalReferencePartition G E).finsupport x,
        actualCanonicalReferencePartition G E i x • actualCanonicalReferenceOperators G E i σ x v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro v
  change (∑ i ∈ (actualCanonicalReferencePartition G E).finsupport x,
    actualCanonicalReferencePartition G E i x • actualCanonicalReferenceOperators G E i σ x) v = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

theorem actualCanonicalReference_mem_domain {i : Fin 3} {x : Ambient d} :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    letI := ambient_sigmaCompact G
    letI := ambient_normal G
    i ∈ (actualCanonicalReferencePartition G E).finsupport x →
      x ∈ actualCanonicalReferenceDomains G E i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro hi
  exact actualCanonicalReferencePartition_subordinate G E i
    (subset_closure (((actualCanonicalReferencePartition G E).mem_finsupport x).mp hi))

theorem actualGlobalCanonicalReference_eq_outer (x : Ambient d)
    (hx : actualCanonicalReferenceEndCutoff G E true x = 1)
    (σ : (y : Ambient d) → E.AmbientFiber y) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  actualGlobalCanonicalReference G E σ x =
      actualCanonicalLocalConnection E.bundle E.outer σ x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hi : actualCanonicalReferenceEndCutoff G E false x = 0 := by
    have h := actualCanonicalReferenceEndCutoff_sum_le_one G E x
    have hn : 0 ≤ actualCanonicalReferenceEndCutoff G E false x :=
      ((actualCanonicalReferenceEndCutoffData G E false).bounds x).1
    rw [hx] at h
    linarith
  rw [actualGlobalCanonicalReference_apply, hx, hi]
  simp

theorem actualGlobalCanonicalReference_eq_inner (x : Ambient d)
    (hx : actualCanonicalReferenceEndCutoff G E false x = 1)
    (σ : (y : Ambient d) → E.AmbientFiber y) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  actualGlobalCanonicalReference G E σ x =
      actualCanonicalLocalConnection E.bundle E.inner σ x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have ho : actualCanonicalReferenceEndCutoff G E true x = 0 := by
    have h := actualCanonicalReferenceEndCutoff_sum_le_one G E x
    have hn : 0 ≤ actualCanonicalReferenceEndCutoff G E true x :=
      ((actualCanonicalReferenceEndCutoffData G E true).bounds x).1
    rw [hx] at h
    linarith
  rw [actualGlobalCanonicalReference_apply, hx, ho]
  simp

/-- The actual common width has been supplied by the original compact sphere,
not assumed of E. Parallelism here is in the canonical SAME-metric frame. -/
theorem actualGlobalCanonicalReference_compact_parallel :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  ∃ r : ℝ, 0 < r ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ambientCore d (globalOuterCollar d p) ∈ E.outer.baseSet ∧
        ∀ v : SU2Model, actualGlobalCanonicalReference G E
          (fun x => actualCanonicalFrameMap E.bundle E.outer x v)
          (ambientCore d (globalOuterCollar d p)) = 0) ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ambientCore d (globalInnerCollar d p) ∈ E.inner.baseSet ∧
        ∀ v : SU2Model, actualGlobalCanonicalReference G E
          (fun x => actualCanonicalFrameMap E.bundle E.inner x v)
          (ambientCore d (globalInnerCollar d p)) = 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  refine ⟨actualCanonicalReferenceCommonWidth G E,
    actualCanonicalReferenceCommonWidth_pos G E, ?_, ?_⟩
  · intro p hp
    have h := actualCanonicalReferenceEndCutoff_compact G E true p hp
    refine ⟨h.2, ?_⟩
    intro v
    have hc : actualCanonicalReferenceEndCutoff G E true
        (ambientCore d (globalOuterCollar d p)) = 1 := h.1
    have hx : ambientCore d (globalOuterCollar d p) ∈ E.outer.baseSet := h.2
    exact (actualGlobalCanonicalReference_eq_outer G E _ hc
      (fun x => actualCanonicalFrameMap E.bundle E.outer x v)).trans
        (actualCanonicalLocalConnection_parallel E.bundle E.outer _ hx v)
  · intro p hp
    have h := actualCanonicalReferenceEndCutoff_compact G E false p hp
    refine ⟨h.2, ?_⟩
    intro v
    have hc : actualCanonicalReferenceEndCutoff G E false
        (ambientCore d (globalInnerCollar d p)) = 1 := h.1
    have hx : ambientCore d (globalInnerCollar d p) ∈ E.inner.baseSet := h.2
    exact (actualGlobalCanonicalReference_eq_inner G E _ hc
      (fun x => actualCanonicalFrameMap E.bundle E.inner x v)).trans
        (actualCanonicalLocalConnection_parallel E.bundle E.inner _ hx v)

/-- Entire original ends, including zero, use precisely the corresponding
canonical local connection. Literal old-frame tangential comparison is separate. -/
theorem actualGlobalCanonicalReference_outerEnd
    (p : UnitS3 × EndTime) (σ : (x : Ambient d) → E.AmbientFiber x) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  actualGlobalCanonicalReference G E σ (outerEnd d p) =
      actualCanonicalLocalConnection E.bundle E.outer σ (outerEnd d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact actualGlobalCanonicalReference_eq_outer G E _
    (actualCanonicalReferenceEndCutoff_originalEnd G E true p) σ

theorem actualGlobalCanonicalReference_innerEnd
    (p : UnitS3 × EndTime) (σ : (x : Ambient d) → E.AmbientFiber x) :
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  actualGlobalCanonicalReference G E σ (innerEndMap d p) =
      actualCanonicalLocalConnection E.bundle E.inner σ (innerEndMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact actualGlobalCanonicalReference_eq_inner G E _
    (actualCanonicalReferenceEndCutoff_originalEnd G E false p) σ

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientGlobalReference
end
end

/- BEGIN EXACT BODY 8: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientGlobalCompatibility -/
section

/-!
The actual three-term patched connection preserves the SAME complex structure,
Hermitian metric and determinant. Every local compatibility hypothesis is
supplied by the constructed seed or canonical frame operator on its actual
support. The output is the literal original AmbientSU2Condition, with its
original global smooth sections and every original ambient tangent vector.
No framed-reference predicate or characteristic value is changed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027
open NativeActualCanonicalAmbientLocalConnection NativeActualCanonicalAmbientLocalCompatibility
open NativeActualCanonicalAmbientGlobalReference NativeActualAmbientSU2Connection

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientGlobalCompatibility
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

theorem actualCanonicalReferenceOperators_complexLeibniz
    (i : Fin 3) (x : Ambient d) (hx : x ∈ actualCanonicalReferenceDomains G E i) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (f : Ambient d → ℂ) (σ : (y : Ambient d) → E.AmbientFiber y),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f → ASDReference.SmoothAmbientSection E σ →
      ∀ v : TangentSpace (𝓡 4) x,
      actualCanonicalReferenceOperators G E i (fun y => f y • σ y) x v =
        f x • actualCanonicalReferenceOperators G E i σ x v +
          (mvfderiv (𝓡 4) f x v) • σ x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro f σ hf hσ v
  have hs : ContMDiff (𝓡 4) IF ∞
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model E.AmbientFiber)) := hσ
  fin_cases i
  · exact NativeActualAmbientSU2Connection.globalConnection_complexLeibniz E.bundle f σ hf hs x v
  · exact actualCanonicalLocalConnection_complexLeibniz E.bundle E.inner x hx f σ
      (hf.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) v
  · exact actualCanonicalLocalConnection_complexLeibniz E.bundle E.outer x hx f σ
      (hf.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) v

theorem actualCanonicalReferenceOperators_hermitian
    (i : Fin 3) (x : Ambient d) (hx : x ∈ actualCanonicalReferenceDomains G E i) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ σ τ : (y : Ambient d) → E.AmbientFiber y,
      ASDReference.SmoothAmbientSection E σ → ASDReference.SmoothAmbientSection E τ →
      ∀ v : TangentSpace (𝓡 4) x,
      mvfderiv (𝓡 4) (fun y => inner ℂ (σ y) (τ y)) x v =
        inner ℂ (actualCanonicalReferenceOperators G E i σ x v) (τ x) +
          inner ℂ (σ x) (actualCanonicalReferenceOperators G E i τ x v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro σ τ hσ hτ v
  have hs : ContMDiff (𝓡 4) IF ∞
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model E.AmbientFiber)) := hσ
  have ht : ContMDiff (𝓡 4) IF ∞
      (fun y => (TotalSpace.mk' SU2Model y (τ y) : TotalSpace SU2Model E.AmbientFiber)) := hτ
  fin_cases i
  · exact NativeActualAmbientSU2Connection.globalConnection_hermitian E.bundle σ τ hs ht x v
  · exact actualCanonicalLocalConnection_hermitian E.bundle E.inner x hx σ τ
      (hs.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)) v
  · exact actualCanonicalLocalConnection_hermitian E.bundle E.outer x hx σ τ
      (hs.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)) v

theorem actualCanonicalReferenceOperators_determinant
    (i : Fin 3) (x : Ambient d) (hx : x ∈ actualCanonicalReferenceDomains G E i) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ σ τ : (y : Ambient d) → E.AmbientFiber y,
      ASDReference.SmoothAmbientSection E σ → ASDReference.SmoothAmbientSection E τ →
      ∀ v : TangentSpace (𝓡 4) x,
      mvfderiv (𝓡 4) (fun y => E.bundle.determinant y ![σ y, τ y]) x v =
        E.bundle.determinant x ![actualCanonicalReferenceOperators G E i σ x v, τ x] +
          E.bundle.determinant x ![σ x, actualCanonicalReferenceOperators G E i τ x v] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro σ τ hσ hτ v
  have hs : ContMDiff (𝓡 4) IF ∞
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model E.AmbientFiber)) := hσ
  have ht : ContMDiff (𝓡 4) IF ∞
      (fun y => (TotalSpace.mk' SU2Model y (τ y) : TotalSpace SU2Model E.AmbientFiber)) := hτ
  fin_cases i
  · exact NativeActualAmbientSU2Connection.globalConnection_determinant E.bundle σ τ hs ht x v
  · exact actualCanonicalLocalConnection_determinant E.bundle E.inner x hx σ τ
      (hs.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)) v
  · exact actualCanonicalLocalConnection_determinant E.bundle E.outer x hx σ τ
      (hs.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)) v

theorem actualGlobalCanonicalReference_complexLeibniz :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (f : Ambient d → ℂ) (σ : (y : Ambient d) → E.AmbientFiber y),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f → ASDReference.SmoothAmbientSection E σ →
      ∀ (x : Ambient d) (v : TangentSpace (𝓡 4) x),
      actualGlobalCanonicalReference G E (fun y => f y • σ y) x v =
        f x • actualGlobalCanonicalReference G E σ x v + (mvfderiv (𝓡 4) f x v) • σ x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro f σ hf hσ x v
  rw [actualGlobalCanonicalReference_apply_finsupport, actualGlobalCanonicalReference_apply_finsupport]
  calc
    _ = ∑ i ∈ (actualCanonicalReferencePartition G E).finsupport x,
        actualCanonicalReferencePartition G E i x •
          (f x • actualCanonicalReferenceOperators G E i σ x v +
            (mvfderiv (𝓡 4) f x v) • σ x) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [actualCanonicalReferenceOperators_complexLeibniz G E i x
        (actualCanonicalReference_mem_domain G E hi) f σ hf hσ v]
    _ = f x • (∑ i ∈ (actualCanonicalReferencePartition G E).finsupport x,
          actualCanonicalReferencePartition G E i x • actualCanonicalReferenceOperators G E i σ x v) +
        (∑ i ∈ (actualCanonicalReferencePartition G E).finsupport x,
          actualCanonicalReferencePartition G E i x) • ((mvfderiv (𝓡 4) f x v) • σ x) := by
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact smul_comm _ _ _
    _ = _ := by rw [(actualCanonicalReferencePartition G E).sum_finsupport x (mem_univ x), one_smul]

theorem actualGlobalCanonicalReference_hermitian :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ σ τ : (y : Ambient d) → E.AmbientFiber y,
      ASDReference.SmoothAmbientSection E σ → ASDReference.SmoothAmbientSection E τ →
      ∀ (x : Ambient d) (v : TangentSpace (𝓡 4) x),
      mvfderiv (𝓡 4) (fun y => inner ℂ (σ y) (τ y)) x v =
        inner ℂ (actualGlobalCanonicalReference G E σ x v) (τ x) +
          inner ℂ (σ x) (actualGlobalCanonicalReference G E τ x v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro σ τ hσ hτ x v
  symm
  rw [← physicalHermitian_apply E.bundle x, ← physicalHermitian_apply E.bundle x,
    actualGlobalCanonicalReference_apply_finsupport, actualGlobalCanonicalReference_apply_finsupport,
    realBilinear_weighted_sum]
  calc
    _ = ∑ i ∈ (actualCanonicalReferencePartition G E).finsupport x,
        actualCanonicalReferencePartition G E i x •
          (mvfderiv (𝓡 4) (fun y => inner ℂ (σ y) (τ y)) x v) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [physicalHermitian_apply, physicalHermitian_apply,
        ← actualCanonicalReferenceOperators_hermitian G E i x
          (actualCanonicalReference_mem_domain G E hi) σ τ hσ hτ v]
    _ = _ := by rw [← Finset.sum_smul,
      (actualCanonicalReferencePartition G E).sum_finsupport x (mem_univ x), one_smul]

theorem actualGlobalCanonicalReference_determinant :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ σ τ : (y : Ambient d) → E.AmbientFiber y,
      ASDReference.SmoothAmbientSection E σ → ASDReference.SmoothAmbientSection E τ →
      ∀ (x : Ambient d) (v : TangentSpace (𝓡 4) x),
      mvfderiv (𝓡 4) (fun y => E.bundle.determinant y ![σ y, τ y]) x v =
        E.bundle.determinant x ![actualGlobalCanonicalReference G E σ x v, τ x] +
          E.bundle.determinant x ![σ x, actualGlobalCanonicalReference G E τ x v] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro σ τ hσ hτ x v
  symm
  rw [← physicalDeterminant_apply E.bundle x, ← physicalDeterminant_apply E.bundle x,
    actualGlobalCanonicalReference_apply_finsupport, actualGlobalCanonicalReference_apply_finsupport,
    realBilinear_weighted_sum]
  calc
    _ = ∑ i ∈ (actualCanonicalReferencePartition G E).finsupport x,
        actualCanonicalReferencePartition G E i x •
          (mvfderiv (𝓡 4) (fun y => E.bundle.determinant y ![σ y, τ y]) x v) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [physicalDeterminant_apply, physicalDeterminant_apply,
        ← actualCanonicalReferenceOperators_determinant G E i x
          (actualCanonicalReference_mem_domain G E hi) σ τ hσ hτ v]
    _ = _ := by rw [← Finset.sum_smul,
      (actualCanonicalReferencePartition G E).sum_finsupport x (mem_univ x), one_smul]

/-- The literal original SU(2) condition on the actual constructed connection. -/
theorem actualGlobalCanonicalReference_SU2 :
    ASDReference.AmbientSU2Condition E (actualGlobalCanonicalReference G E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨actualGlobalCanonicalReference_complexLeibniz G E,
    actualGlobalCanonicalReference_hermitian G E, actualGlobalCanonicalReference_determinant G E⟩

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientGlobalCompatibility
end
end

/- BEGIN EXACT BODY 9: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndTrace -/
section

/-!
At EVERY original EndTime, including zero, the actual connection pulled back
along the original S3 slice annihilates the literal original supplied frame.
This uses the actual slice chain rule and its constant canonical coefficients.
No equality of ambient germs across the compact side is inferred from end
values. The two Boolean ends, original tangent vectors and original time are
unchanged. No characteristic-integral or transgression identity is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027
open NativeActualCanonicalAmbientEndFrameRegularity NativeActualCanonicalAmbientLocalConnection
open NativeActualCanonicalAmbientGlobalReference NativeActualAmbientReferenceNecessity

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndTrace
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The original time slice itself; no shifted cylinder is introduced. -/
def actualOriginalEndSlice (d : ImmersedDisk K) (side : Bool) (t : EndTime) :
    UnitS3 → Ambient d := fun s => originalEndWithZero d side (s, t)

theorem actualOriginalEndSlice_eq_seam (side : Bool) (t : EndTime) :
    actualOriginalEndSlice d side t =
      fun s => originalSeamMap d side (s, seamTimeOfEndTime d t) := by
  funext s
  exact (originalSeamMap_nonnegative_time d side (s, t)).symm

theorem actualOriginalEndSlice_smooth (side : Bool) (t : EndTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 3) (𝓡 4) ∞ (actualOriginalEndSlice d side t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualOriginalEndSlice_eq_seam]
  exact (original_seam_immersion G side).contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const)

/-- The old-frame coefficients are exactly constant on the whole actual slice. -/
theorem actualCanonicalOuterCoefficients_originalSlice (t : EndTime) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualCanonicalCoefficientSection E.bundle E.outer
      (fun x => E.outer.symmL ℂ x v) ∘ actualOriginalEndSlice d true t =
      (fun _ : UnitS3 => v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  funext s
  change actualCanonicalCoordinatesMap E.bundle E.outer (outerEnd d (s, t))
    (E.outer.symmL ℂ (outerEnd d (s, t)) v) = v
  rw [← actualCanonicalOuterFrameMap_originalEnd G E (s, t) v]
  exact actualCanonicalCoordinatesMap_frameMap E.bundle E.outer _ (E.outer_end ⟨(s, t), rfl⟩) v

/-- The actual native chain rule along the original sphere supplies the trace.
This remains valid at time zero without a compact-side germ equality. -/
theorem actualCanonicalOuterLocalConnection_originalTrace
    (t : EndTime) (s : UnitS3) (a : TangentSpace (𝓡 3) s) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualCanonicalLocalConnection E.bundle E.outer
      (fun x => E.outer.symmL ℂ x v) (outerEnd d (s, t))
      (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d true t) s a) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hx : outerEnd d (s, t) ∈ E.outer.baseSet := E.outer_end ⟨(s, t), rfl⟩
  have hs := (actualFrameSection_smoothOn E.bundle E.outer v).contMDiffAt
    (E.outer.open_baseSet.mem_nhds hx)
  have hc := actualCanonicalCoefficientSection_mdifferentiableAt E.bundle E.outer
    (fun x => E.outer.symmL ℂ x v) (outerEnd d (s, t)) hx
    (hs.mdifferentiableAt (by simp))
  have hd := mvfderiv_comp s hc
    ((actualOriginalEndSlice_smooth G true t).mdifferentiableAt (by simp))
  rw [actualCanonicalOuterCoefficients_originalSlice G E t v, mvfderiv_const] at hd
  have hz := congrArg (fun L : TangentSpace (𝓡 3) s →L[ℝ] SU2Model => L a) hd
  have hzero : mvfderiv (𝓡 4)
      (actualCanonicalCoefficientSection E.bundle E.outer (fun x => E.outer.symmL ℂ x v))
      (outerEnd d (s, t))
      (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d true t) s a) = 0 := by
    simpa only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
      actualOriginalEndSlice, originalEndWithZero, originalEndBoundary, outerEnd] using hz.symm
  change actualCanonicalFrameMap E.bundle E.outer (outerEnd d (s, t))
    (mvfderiv (𝓡 4)
      (actualCanonicalCoefficientSection E.bundle E.outer (fun x => E.outer.symmL ℂ x v))
      (outerEnd d (s, t))
      (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d true t) s a)) = 0
  rw [hzero, map_zero]

/-- Literal original frame and literal original EndTime for the actual global
connection, on every original sphere tangent. -/
theorem actualGlobalCanonicalReference_outerTrace
    (t : EndTime) (s : UnitS3) (a : TangentSpace (𝓡 3) s) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualGlobalCanonicalReference G E (fun x => E.outer.symmL ℂ x v) (outerEnd d (s, t))
      (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d true t) s a) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualGlobalCanonicalReference_outerEnd G E]
  exact actualCanonicalOuterLocalConnection_originalTrace G E t s a v

/-- The old-frame coefficients are exactly constant on the whole actual slice. -/
theorem actualCanonicalInnerCoefficients_originalSlice (t : EndTime) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualCanonicalCoefficientSection E.bundle E.inner
      (fun x => E.inner.symmL ℂ x v) ∘ actualOriginalEndSlice d false t =
      (fun _ : UnitS3 => v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  funext s
  change actualCanonicalCoordinatesMap E.bundle E.inner (innerEndMap d (s, t))
    (E.inner.symmL ℂ (innerEndMap d (s, t)) v) = v
  rw [← actualCanonicalInnerFrameMap_originalEnd G E (s, t) v]
  exact actualCanonicalCoordinatesMap_frameMap E.bundle E.inner _ (E.inner_end ⟨(s, t), rfl⟩) v

/-- The actual native chain rule along the original sphere supplies the trace.
This remains valid at time zero without a compact-side germ equality. -/
theorem actualCanonicalInnerLocalConnection_originalTrace
    (t : EndTime) (s : UnitS3) (a : TangentSpace (𝓡 3) s) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualCanonicalLocalConnection E.bundle E.inner
      (fun x => E.inner.symmL ℂ x v) (innerEndMap d (s, t))
      (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d false t) s a) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hx : innerEndMap d (s, t) ∈ E.inner.baseSet := E.inner_end ⟨(s, t), rfl⟩
  have hs := (actualFrameSection_smoothOn E.bundle E.inner v).contMDiffAt
    (E.inner.open_baseSet.mem_nhds hx)
  have hc := actualCanonicalCoefficientSection_mdifferentiableAt E.bundle E.inner
    (fun x => E.inner.symmL ℂ x v) (innerEndMap d (s, t)) hx
    (hs.mdifferentiableAt (by simp))
  have hd := mvfderiv_comp s hc
    ((actualOriginalEndSlice_smooth G false t).mdifferentiableAt (by simp))
  rw [actualCanonicalInnerCoefficients_originalSlice G E t v, mvfderiv_const] at hd
  have hz := congrArg (fun L : TangentSpace (𝓡 3) s →L[ℝ] SU2Model => L a) hd
  have hzero : mvfderiv (𝓡 4)
      (actualCanonicalCoefficientSection E.bundle E.inner (fun x => E.inner.symmL ℂ x v))
      (innerEndMap d (s, t))
      (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d false t) s a) = 0 := by
    simpa only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
      actualOriginalEndSlice, originalEndWithZero, originalEndBoundary, innerEndMap] using hz.symm
  change actualCanonicalFrameMap E.bundle E.inner (innerEndMap d (s, t))
    (mvfderiv (𝓡 4)
      (actualCanonicalCoefficientSection E.bundle E.inner (fun x => E.inner.symmL ℂ x v))
      (innerEndMap d (s, t))
      (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d false t) s a)) = 0
  rw [hzero, map_zero]

/-- Literal original frame and literal original EndTime for the actual global
connection, on every original sphere tangent. -/
theorem actualGlobalCanonicalReference_innerTrace
    (t : EndTime) (s : UnitS3) (a : TangentSpace (𝓡 3) s) (v : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualGlobalCanonicalReference G E (fun x => E.inner.symmL ℂ x v) (innerEndMap d (s, t))
      (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d false t) s a) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualGlobalCanonicalReference_innerEnd G E]
  exact actualCanonicalInnerLocalConnection_originalTrace G E t s a v

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientEndTrace
end
end

/- BEGIN EXACT BODY 10: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientOldFrame -/
section

/-!
Only when an ORIGINAL AmbientFramedReference actually exists, its native
parallelism and original metric/determinant compatibility force the given raw
frames to be SU(2) on its compact collars. The proof follows the actual signed
seam to the SAME original time-zero point and applies the real mean-value
zero-derivative theorem. This supplies a one-way old-to-canonical frame
comparison. It neither assumes compact unitarity from end values nor makes
the old and corrected predicates equivalent for arbitrary admissible E.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalReduction
open KnotHolonomy.ContractRevision20261026.NativeActualSectionUnitaryFrame
open KnotHolonomy.ContractRevision20261027
open NativeActualCompactFrameVariation NativeActualAmbientReferenceNecessity
open NativeActualAmbientReferenceDeterminantNecessity
open NativeActualCanonicalAmbientEndFrame NativeActualCanonicalAmbientEndFrameRegularity
open NativeActualCanonicalAmbientLocalConnection

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientOldFrame
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d)

def actualInnerReferenceSeamCurve (s : UnitS3) : ℝ → Ambient d :=
  Function.extend (Subtype.val : SeamTime d → ℝ)
    (fun t => (originalSeamHomeomorph G false) (s, t))
    (fun _ => innerEndMap d (s, endTimeZero))

theorem actualInnerReferenceSeamCurve_apply (s : UnitS3) (t : SeamTime d) :
    actualInnerReferenceSeamCurve G s t.val = originalSeamMap d false (s, t) :=
  Subtype.val_injective.extend_apply _ _ t

theorem actualInnerReferenceSeamCurve_smoothAt (s : UnitS3) (t : ℝ)
    (ht : -globalCollarWidth d < t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ) (𝓡 4) ∞ (actualInnerReferenceSeamCurve G s) t := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q : SeamTime d := ⟨t, ht⟩
  apply (contMDiffAt_subtype_iff (x := q)).mp
  have he : (fun v : SeamTime d => actualInnerReferenceSeamCurve G s v.val) =
      (fun v : SeamTime d => originalSeamMap d false (s, v)) := by
    funext v
    exact actualInnerReferenceSeamCurve_apply G s v
  rw [he]
  exact ((original_seam_immersion G false).contMDiff.comp
    (contMDiff_const.prodMk contMDiff_id)).contMDiffAt

theorem actualInnerReferenceSeamCurve_compact (s : UnitS3) (t : ℝ)
    (ht : -globalCollarWidth d < t) (ht0 : t ≤ 0) :
    actualInnerReferenceSeamCurve G s t =
      ambientCore d (globalInnerCollar d (s, ⟨-t, neg_nonneg.mpr ht0, by linarith⟩)) := by
  let q : SeamTime d := ⟨t, ht⟩
  change actualInnerReferenceSeamCurve G s q.val = _
  rw [actualInnerReferenceSeamCurve_apply]
  change (if h : t ≤ 0 then ambientCore d
    (globalInnerCollar d (s, compactSeamTime d q h)) else _) = _
  rw [dif_pos ht0]
  rfl

theorem actualInnerReferenceSeamCurve_zero (s : UnitS3) :
    actualInnerReferenceSeamCurve G s 0 = innerEndMap d (s, endTimeZero) := by
  change actualInnerReferenceSeamCurve G s (seamTimeOfEndTime d endTimeZero).val = _
  rw [actualInnerReferenceSeamCurve_apply]
  exact originalSeamMap_nonnegative_time d false (s, endTimeZero)

/-- The previously verified actual outer curve is reused verbatim. -/
def actualReferenceSeamCurve (side : Bool) (s : UnitS3) : ℝ → Ambient d :=
  match side with
  | false => actualInnerReferenceSeamCurve G s
  | true => actualOuterSeamRealCurve G s

theorem actualReferenceSeamCurve_smoothAt (side : Bool) (s : UnitS3) (t : ℝ)
    (ht : -globalCollarWidth d < t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ) (𝓡 4) ∞ (actualReferenceSeamCurve G side s) t := by
  cases side
  · exact actualInnerReferenceSeamCurve_smoothAt G s t ht
  · exact actualOuterSeamRealCurve_smoothAt G s t ht

theorem actualReferenceSeamCurve_compact (side : Bool) (s : UnitS3) (t : ℝ)
    (ht : -globalCollarWidth d < t) (ht0 : t ≤ 0) :
    actualReferenceSeamCurve G side s t =
      ambientCore d (originalCollarMap d side (s, ⟨-t, neg_nonneg.mpr ht0, by linarith⟩)) := by
  cases side
  · exact actualInnerReferenceSeamCurve_compact G s t ht ht0
  · exact actualOuterSeamRealCurve_compact G s t ht ht0

theorem actualReferenceSeamCurve_zero (side : Bool) (s : UnitS3) :
    actualReferenceSeamCurve G side s 0 = originalEndWithZero d side (s, endTimeZero) := by
  cases side
  · exact actualInnerReferenceSeamCurve_zero G s
  · exact actualOuterSeamRealCurve_zero G s

/-- The actual entire radial segment lies in the given original compact collar.
The ambient derivative-zero hypothesis will be supplied by native old-reference
parallelism, not by any desired integral or endpoint conclusion. -/
theorem actualOriginalCompactScalar_eq_end (side : Bool) (r : ℝ)
    (f : Ambient d → ℂ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f (ambientCore d (originalCollarMap d side p))) →
    (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
      ∀ z : TangentSpace (𝓡 4) (ambientCore d (originalCollarMap d side p)),
        mvfderiv (𝓡 4) f (ambientCore d (originalCollarMap d side p)) z = 0) →
    ∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
      f (ambientCore d (originalCollarMap d side p)) =
        f (originalEndWithZero d side (p.1, endTimeZero)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hsm hzero p hp
  let t : ℝ := p.2.val
  have ht0 : 0 ≤ t := p.2.property.1
  have htδ : t < globalCollarWidth d := p.2.property.2
  let g : ℝ → ℂ := f ∘ actualReferenceSeamCurve G side p.1
  have hcurve (a : ℝ) (ha : a ∈ Icc (-t) 0) :
      ∃ qa : UnitS3 × CollarTime (globalCollarWidth d), qa.2.val < r ∧
        actualReferenceSeamCurve G side p.1 a = ambientCore d (originalCollarMap d side qa) := by
    have haδ : -globalCollarWidth d < a := by linarith [ha.1]
    refine ⟨(p.1, ⟨-a, by linarith [ha.2], by linarith⟩), ?_, ?_⟩
    · change -a < r
      linarith [ha.1]
    · exact actualReferenceSeamCurve_compact G side p.1 a haδ ha.2
  have hg (a : ℝ) (ha : a ∈ Icc (-t) 0) : ContDiffAt ℝ ∞ g a := by
    obtain ⟨qa, hqr, he⟩ := hcurve a ha
    have hs : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f (actualReferenceSeamCurve G side p.1 a) := by
      rw [he]
      exact hsm qa hqr
    exact (hs.comp a (actualReferenceSeamCurve_smoothAt G side p.1 a
      (by linarith [ha.1]))).contDiffAt
  have hz (a : ℝ) (ha : a ∈ Ico (-t) 0) : HasDerivAt g 0 a := by
    have hac : a ∈ Icc (-t) 0 := ⟨ha.1, ha.2.le⟩
    obtain ⟨qa, hqr, he⟩ := hcurve a hac
    have hs : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f (actualReferenceSeamCurve G side p.1 a) := by
      rw [he]
      exact hsm qa hqr
    have hder : mvfderiv (𝓡 4) f (actualReferenceSeamCurve G side p.1 a) = 0 := by
      rw [he]
      ext z
      exact hzero qa hqr z
    have hc := mvfderiv_comp a (hs.mdifferentiableAt (by simp))
      ((actualReferenceSeamCurve_smoothAt G side p.1 a
        (by linarith [ha.1])).mdifferentiableAt (by simp))
    rw [hder, ContinuousLinearMap.zero_comp] at hc
    have hev := congrArg
      (fun L : TangentSpace 𝓘(ℝ) a →L[ℝ] ℂ =>
        L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm 1)) hc
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hev
    change (fderiv ℝ g a)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm 1)) = 0 at hev
    rw [ContinuousLinearEquiv.apply_symm_apply] at hev
    have hd : deriv g a = 0 := by
      simpa only [g, fderiv_apply_one_eq_deriv] using hev
    exact hd ▸ ((hg a hac).differentiableAt (by simp)).hasDerivAt
  have hcont : ContinuousOn g (Icc (-t) 0) :=
    fun a ha => (hg a ha).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun a ha => (hz a ha).hasDerivWithinAt)
    0 (show (0 : ℝ) ∈ Icc (-t) 0 from ⟨by linarith, le_rfl⟩)
  have hleft : actualReferenceSeamCurve G side p.1 (-t) =
      ambientCore d (originalCollarMap d side p) := by
    apply (actualReferenceSeamCurve_compact G side p.1 (-t)
      (by linarith) (by linarith)).trans
    apply congrArg (fun q => ambientCore d (originalCollarMap d side q))
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp only [neg_neg, t]
  change f (actualReferenceSeamCurve G side p.1 0) =
    f (actualReferenceSeamCurve G side p.1 (-t)) at hconst
  rw [actualReferenceSeamCurve_zero, hleft] at hconst
  exact hconst.symm

section NativeFrame
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]
variable (B : NativeSU2Bundle.{u} M)
variable (e : Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

theorem actualFrameGram_smoothAt (x : M) (hx : x ∈ e.baseSet) (v w : SU2Model) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => inner ℂ (e.symmL ℂ y v) (e.symmL ℂ y w)) x := by
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => inner ℂ (e.symmL ℂ y v) (e.symmL ℂ y w)) e.baseSet :=
    (actualFrameHermitianPairing_contMDiffOn B e).comp
      ((contMDiff_id.prodMk
        (contMDiff_const : ContMDiff (𝓡 4)
          (𝓘(ℝ, SU2Model).prod 𝓘(ℝ, SU2Model)) ∞ (fun _ : M => (v, w)))).contMDiffOn)
      (fun y hy => hy)
  exact hs.contMDiffAt (e.open_baseSet.mem_nhds hx)

/-- A public interface to the already established pointwise normalization
computation; its two premises will be supplied from the old native reference. -/
theorem actualCanonicalFrameMap_eq_original_of_unitaryDet
    (x : M) (hx : x ∈ e.baseSet)
    (hi : ∀ v w : SU2Model,
      inner ℂ (e.symmL ℂ x v) (e.symmL ℂ x w) = inner ℂ v w)
    (hd : ∀ v w : SU2Model,
      B.determinant x ![e.symmL ℂ x v, e.symmL ℂ x w] =
        v 0 * w 1 - v 1 * w 0) (v : SU2Model) :
    actualCanonicalFrameMap B e x v = e.symmL ℂ x v := by
  let f : SU2Model →ₗᵢ[ℂ] B.Fiber x :=
    (e.symmL ℂ x).toLinearMap.isometryOfInner hi
  have hn : ‖actualFrameFirstVector B e x‖ = 1 :=
    (f.norm_map (EuclideanSpace.basisFun (Fin 2) ℂ 0)).trans (by simp)
  have hu : actualCanonicalFrameUnit B e x = actualFrameFirstVector B e x := by
    simp only [actualCanonicalFrameUnit, hn, Complex.ofReal_one, inv_one, one_smul]
  have hc : actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
      (actualCanonicalFrameUnit_norm B e x hx) (e.symmL ℂ x v) = v := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change actualNativeDeterminantCoordinates B x (actualCanonicalFrameUnit B e x)
        (e.symmL ℂ x v) (0 : Fin 2) = v 0
      rw [actualNativeDeterminantCoordinates_zero, hu]
      exact (hi (EuclideanSpace.basisFun (Fin 2) ℂ 0) v).trans
        (EuclideanSpace.basisFun_inner (ι := Fin 2) (𝕜 := ℂ) v (0 : Fin 2))
    · change actualNativeDeterminantCoordinates B x (actualCanonicalFrameUnit B e x)
        (e.symmL ℂ x v) (1 : Fin 2) = v 1
      rw [actualNativeDeterminantCoordinates_one, hu]
      change B.determinant x ![e.symmL ℂ x (EuclideanSpace.basisFun (Fin 2) ℂ 0),
        e.symmL ℂ x v] = v 1
      rw [hd]
      simp
  rw [actualCanonicalFrameMap_apply B e x hx]
  apply (actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
    (actualCanonicalFrameUnit_norm B e x hx)).injective
  change (actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
      (actualCanonicalFrameUnit_norm B e x hx))
    ((actualNativeUnitCoordinates B x (actualCanonicalFrameUnit B e x)
      (actualCanonicalFrameUnit_norm B e x hx)).symm v) = _
  rw [LinearIsometryEquiv.apply_symm_apply, hc]

end NativeFrame

variable (E : FramedSU2Bundle.{u} d G)

/-- Every premise here is literal data from the old reference and its original
end fields. The theorem follows the actual compact radial path. -/
theorem actualOriginalParallelFrame_compactSU2
    (A : ASDReference.AmbientConnection E) (hA : ASDReference.AmbientSU2Condition E A)
    (side : Bool)
    (e : letI := G.ambientCharts;
      Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
    [e.IsLinear ℂ] [MemTrivializationAtlas e] (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
      ambientCore d (originalCollarMap d side p) ∈ e.baseSet ∧
      ∀ v : SU2Model, A (fun y => e.symmL ℂ y v)
        (ambientCore d (originalCollarMap d side p)) = 0) →
    (∀ s : UnitS3,
      (∀ v w : SU2Model,
        inner ℂ (e.symmL ℂ (originalEndWithZero d side (s, endTimeZero)) v)
          (e.symmL ℂ (originalEndWithZero d side (s, endTimeZero)) w) = inner ℂ v w) ∧
      (∀ v w : SU2Model,
        E.bundle.determinant (originalEndWithZero d side (s, endTimeZero))
          ![e.symmL ℂ (originalEndWithZero d side (s, endTimeZero)) v,
            e.symmL ℂ (originalEndWithZero d side (s, endTimeZero)) w] = v 0 * w 1 - v 1 * w 0)) →
    ∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
      ambientCore d (originalCollarMap d side p) ∈ e.baseSet ∧
      (∀ v w : SU2Model,
        inner ℂ (e.symmL ℂ (ambientCore d (originalCollarMap d side p)) v)
          (e.symmL ℂ (ambientCore d (originalCollarMap d side p)) w) = inner ℂ v w) ∧
      (∀ v w : SU2Model,
        E.bundle.determinant (ambientCore d (originalCollarMap d side p))
          ![e.symmL ℂ (ambientCore d (originalCollarMap d side p)) v,
            e.symmL ℂ (ambientCore d (originalCollarMap d side p)) w] = v 0 * w 1 - v 1 * w 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro hcollar hend p hp
  refine ⟨(hcollar p hp).1, ?_, ?_⟩
  · intro v w
    have he := actualOriginalCompactScalar_eq_end G side r
      (fun y => inner ℂ (e.symmL ℂ y v) (e.symmL ℂ y w))
      (fun q hq => actualFrameGram_smoothAt E.bundle e _ (hcollar q hq).1 v w)
      (fun q hq z => by
        rw [actualAmbientFrameGramDerivative G E A hA e _ (hcollar q hq).1 v w z,
          (hcollar q hq).2 v, (hcollar q hq).2 w]
        simp) p hp
    exact he.trans ((hend p.1).1 v w)
  · intro v w
    have he := actualOriginalCompactScalar_eq_end G side r
      (fun y => E.bundle.determinant y ![e.symmL ℂ y v, e.symmL ℂ y w])
      (fun q hq => actualFrameDeterminant_smoothAt E.bundle e _ (hcollar q hq).1 v w)
      (fun q hq z => by
        rw [actualAmbientFrameDeterminantDerivative G E A hA e _ (hcollar q hq).1 v w z,
          (hcollar q hq).2 v, (hcollar q hq).2 w]
        simp only [ContinuousLinearMap.zero_apply, actualNativeDeterminant_zero_left,
          actualNativeDeterminant_zero_right, add_zero]) p hp
    exact he.trans ((hend p.1).2 v w)

/-- Actual old-reference existence forces BOTH raw compact frames to coincide
with the same canonical normalization on a supplied common positive width. -/
theorem actualAmbientFramedReference_compactCanonicalEqualsOriginal
    (A : ASDReference.AmbientConnection E) (hA : AmbientFramedReference E A) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ r : ℝ, 0 < r ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ambientCore d (globalOuterCollar d p) ∈ E.outer.baseSet ∧
        ∀ v : SU2Model, actualCanonicalFrameMap E.bundle E.outer
          (ambientCore d (globalOuterCollar d p)) v =
          E.outer.symmL ℂ (ambientCore d (globalOuterCollar d p)) v) ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ambientCore d (globalInnerCollar d p) ∈ E.inner.baseSet ∧
        ∀ v : SU2Model, actualCanonicalFrameMap E.bundle E.inner
          (ambientCore d (globalInnerCollar d p)) v =
          E.inner.symmL ℂ (ambientCore d (globalInnerCollar d p)) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨hSU, _, r, hr, ho, hi⟩ := hA
  have hout := actualOriginalParallelFrame_compactSU2 G E A hSU true E.outer r ho
    (fun s => ⟨E.outer_unitary (s, endTimeZero), E.outer_determinant (s, endTimeZero)⟩)
  have hin := actualOriginalParallelFrame_compactSU2 G E A hSU false E.inner r hi
    (fun s => ⟨E.inner_unitary (s, endTimeZero), E.inner_determinant (s, endTimeZero)⟩)
  refine ⟨r, hr, ?_, ?_⟩
  · intro p hp
    obtain ⟨hx, hi, hd⟩ := hout p hp
    exact ⟨hx, fun v => actualCanonicalFrameMap_eq_original_of_unitaryDet E.bundle E.outer _ hx hi hd v⟩
  · intro p hp
    obtain ⟨hx, hi, hd⟩ := hin p hp
    exact ⟨hx, fun v => actualCanonicalFrameMap_eq_original_of_unitaryDet E.bundle E.inner _ hx hi hd v⟩

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientOldFrame
end
end

/- BEGIN EXACT BODY 11: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientOldParallel -/
section

/-!
A literal old framed reference also annihilates the canonical frame on an
actual common compact collar. The proof supplies an AMBIENT germ equality:
compact-side equality was obtained from the old native reference, and the
other side uses the unchanged original end-frame equality. Their union is an
actual open signed-seam neighborhood, including time zero. No derivative is
transported from a bare boundary value, and no new predicate is defined here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027
open NativeActualAmbientReferenceNecessity NativeActualCanonicalAmbientEndFrameRegularity
open NativeActualCanonicalAmbientOldFrame

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientOldParallel
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualOldParallelProductTopology : TopologicalSpace (Ambient d × SU2Model) :=
  @instTopologicalSpaceProd (Ambient d) SU2Model inferInstance inferInstance

theorem actualOriginalSeamMap_split (side : Bool) (q : UnitS3 × SeamTime d) :
    originalSeamMap d side q =
      if h : q.2.val ≤ 0 then
        ambientCore d (originalCollarMap d side (q.1, compactSeamTime d q.2 h))
      else originalEndWithZero d side (q.1, ⟨q.2.val, le_of_lt (lt_of_not_ge h)⟩) := by
  cases side <;> rfl

include G in
/-- The actual open signed-seam strip joins compact and complete-end
pointwise equalities into a genuine AMBIENT section germ, including time zero. -/
theorem actualOriginalSeamSection_compactGerm {V : Ambient d → Type*}
    (f g : (y : Ambient d) → V y) (side : Bool) (r : ℝ)
    (hcompact : ∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
      f (ambientCore d (originalCollarMap d side p)) =
        g (ambientCore d (originalCollarMap d side p)))
    (hend : ∀ p : UnitS3 × EndTime,
      f (originalEndWithZero d side p) = g (originalEndWithZero d side p))
    (p : UnitS3 × CollarTime (globalCollarWidth d)) (hp : p.2.val < r) :
    ∀ᶠ y in 𝓝 (ambientCore d (originalCollarMap d side p)), f y = g y := by
  let U : Set (UnitS3 × SeamTime d) := {q | -r < q.2.val}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hopen : IsOpen (originalSeamMap d side '' U) :=
    (original_seam_openEmbedding G side).isOpenMap U hU
  let q : UnitS3 × SeamTime d :=
    (p.1, ⟨-p.2.val, by
      change -(globalCollarWidth d) < -p.2.val
      exact neg_lt_neg p.2.property.2⟩)
  have hq : q ∈ U := by
    change -r < -p.2.val
    linarith
  have hq0 : q.2.val ≤ 0 := neg_nonpos.mpr p.2.property.1
  have hqmap : originalSeamMap d side q = ambientCore d (originalCollarMap d side p) := by
    rw [actualOriginalSeamMap_split, dif_pos hq0]
    apply congrArg (fun z => ambientCore d (originalCollarMap d side z))
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change -(-p.2.val) = p.2.val
      ring
  have hx : ambientCore d (originalCollarMap d side p) ∈ originalSeamMap d side '' U :=
    ⟨q, hq, hqmap⟩
  filter_upwards [hopen.mem_nhds hx] with y hy
  rcases hy with ⟨a, ha, rfl⟩
  by_cases hat : a.2.val ≤ 0
  · rw [actualOriginalSeamMap_split, dif_pos hat]
    apply hcompact (a.1, compactSeamTime d a.2 hat)
    change -a.2.val < r
    change -r < a.2.val at ha
    linarith
  · rw [actualOriginalSeamMap_split, dif_neg hat]
    exact hend (a.1, ⟨a.2.val, le_of_lt (lt_of_not_ge hat)⟩)

/-- The two exact frame equalities combine on an OPEN original seam strip,
so their physical section germs agree at every original compact point. -/
theorem actualCanonicalOriginalFrame_compactGerm (side : Bool)
    (e : letI := G.ambientCharts;
      Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
    [e.IsLinear ℂ] [MemTrivializationAtlas e] (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
      ∀ v : SU2Model, actualCanonicalFrameMap E.bundle e
        (ambientCore d (originalCollarMap d side p)) v =
        e.symmL ℂ (ambientCore d (originalCollarMap d side p)) v) →
    (∀ p : UnitS3 × EndTime, ∀ v : SU2Model,
      actualCanonicalFrameMap E.bundle e (originalEndWithZero d side p) v =
        e.symmL ℂ (originalEndWithZero d side p) v) →
    ∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
      ∀ v : SU2Model,
      ∀ᶠ y in 𝓝 (ambientCore d (originalCollarMap d side p)),
        actualCanonicalFrameMap E.bundle e y v = e.symmL ℂ y v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hcompact hend p hp v
  exact actualOriginalSeamSection_compactGerm G
    (fun y => actualCanonicalFrameMap E.bundle e y v) (fun y => e.symmL ℂ y v)
    side r (fun q hq => hcompact q hq v) (fun q => hend q v) p hp

/-- Actual old native parallelism transfers via the supplied open-seam germ.
All bundles, frames, collar maps and time bounds remain the original ones. -/
theorem actualAmbientFramedReference_compactCanonicalParallel
    (A : ASDReference.AmbientConnection E) (hA : AmbientFramedReference E A) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ r : ℝ, 0 < r ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ambientCore d (globalOuterCollar d p) ∈ E.outer.baseSet ∧
        ∀ v : SU2Model, A (fun y => actualCanonicalFrameMap E.bundle E.outer y v)
          (ambientCore d (globalOuterCollar d p)) = 0) ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ambientCore d (globalInnerCollar d p) ∈ E.inner.baseSet ∧
        ∀ v : SU2Model, A (fun y => actualCanonicalFrameMap E.bundle E.inner y v)
          (ambientCore d (globalInnerCollar d p)) = 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨rE, hrE, heo, hei⟩ := actualAmbientFramedReference_compactCanonicalEqualsOriginal G E A hA
  obtain ⟨_, _, rA, hrA, hao, hai⟩ := hA
  refine ⟨min rE rA, lt_min hrE hrA, ?_, ?_⟩
  · intro p hp
    have hpE := hp.trans_le (min_le_left rE rA)
    have hpA := hp.trans_le (min_le_right rE rA)
    have hx := (hao p hpA).1
    refine ⟨hx, ?_⟩
    intro v
    have hg := actualCanonicalOriginalFrame_compactGerm G E true E.outer rE
      (fun q hq => (heo q hq).2) (actualCanonicalOuterFrameMap_originalEnd G E) p hpE v
    have hraw := (actualFrameSection_smoothOn E.bundle E.outer v).contMDiffAt
      (E.outer.open_baseSet.mem_nhds hx)
    have hcanonical : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun y => (TotalSpace.mk' SU2Model y (actualCanonicalFrameMap E.bundle E.outer y v) :
          TotalSpace SU2Model E.AmbientFiber)) (ambientCore d (globalOuterCollar d p)) := by
      exact (((actualCanonicalFrameMap_total_smoothOn E.bundle E.outer).comp
        (contMDiffOn_id.prodMk contMDiffOn_const) (fun y hy => hy)).contMDiffAt
        (E.outer.open_baseSet.mem_nhds hx))
    have hcongr := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hcanonical.mdifferentiableAt (by simp)) (hraw.mdifferentiableAt (by simp)) Filter.univ_mem hg
    exact hcongr.trans ((hao p hpA).2 v)
  · intro p hp
    have hpE := hp.trans_le (min_le_left rE rA)
    have hpA := hp.trans_le (min_le_right rE rA)
    have hx := (hai p hpA).1
    refine ⟨hx, ?_⟩
    intro v
    have hg := actualCanonicalOriginalFrame_compactGerm G E false E.inner rE
      (fun q hq => (hei q hq).2) (actualCanonicalInnerFrameMap_originalEnd G E) p hpE v
    have hraw := (actualFrameSection_smoothOn E.bundle E.inner v).contMDiffAt
      (E.inner.open_baseSet.mem_nhds hx)
    have hcanonical : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun y => (TotalSpace.mk' SU2Model y (actualCanonicalFrameMap E.bundle E.inner y v) :
          TotalSpace SU2Model E.AmbientFiber)) (ambientCore d (globalInnerCollar d p)) := by
      exact (((actualCanonicalFrameMap_total_smoothOn E.bundle E.inner).comp
        (contMDiffOn_id.prodMk contMDiffOn_const) (fun y hy => hy)).contMDiffAt
        (E.inner.open_baseSet.mem_nhds hx))
    have hcongr := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hcanonical.mdifferentiableAt (by simp)) (hraw.mdifferentiableAt (by simp)) Filter.univ_mem hg
    exact hcongr.trans ((hai p hpA).2 v)

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientOldParallel
end
end

/- BEGIN EXACT BODY 12: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientReferenceRevision -/
section

/-!
EXPLICIT NEW EPOCH: CanonicalAmbientReferenceEpoch20261027.

The original AmbientFramedReference and all original contracts remain unchanged.
The only revised bulk condition below is the choice of parallel frame on the
original compact collars: canonical normalization of the SAME supplied frame,
using the SAME bundle, Hermitian metric and determinant. The original baseSets,
collar maps, all times, compatibility and native smoothness are retained.

Actual construction is supplied for every original admissible E. A literal old
reference satisfies the new predicate by the independently proved compact
Gram/determinant constancy and ambient germ comparison. A concrete admissible
witness shows the converse is false, so no equivalence is asserted.

The revised characteristic goals retain ALL original R/H/F/B/b quantifiers,
original reduction antecedents and original curvature-integral definitions.
Only their bulk-reference predicate is revised. Generic reduced-line reference
existence and the full all-reference integral statements remain obligations;
this file does not claim them from the chosen flat-line result.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027
open NativeActualCanonicalAmbientEndFrameRegularity NativeActualCanonicalAmbientGlobalReference
open NativeActualCanonicalAmbientGlobalCompatibility NativeActualCanonicalAmbientEndTrace
open NativeActualCanonicalAmbientOldParallel NativeActualScaledSU2Bundle
open NativeActualAmbientReferenceCounterexample

namespace KnotHolonomy.ContractRevision20261027.CanonicalAmbientReferenceEpoch20261027
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Explicit correction of the compact parallel-frame requirement. This is a
NEW predicate on the SAME original ambient connections, not a replacement of
any old definition or a restriction of the admissible E range. -/
def CanonicalAmbientFramedReference (B : ASDReference.AmbientConnection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact AmbientSU2Compatible E B ∧ CovariantDerivative.ContMDiffCovariantDerivative B ∞ ∧
    ∃ r : ℝ, 0 < r ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ambientCore d (globalOuterCollar d p) ∈ E.outer.baseSet ∧
        ∀ v : SU2Model, B (fun q => actualCanonicalFrameMap E.bundle E.outer q v)
          (ambientCore d (globalOuterCollar d p)) = 0) ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ambientCore d (globalInnerCollar d p) ∈ E.inner.baseSet ∧
        ∀ v : SU2Model, B (fun q => actualCanonicalFrameMap E.bundle E.inner q v)
          (ambientCore d (globalInnerCollar d p)) = 0)

/-- Actual compatible, smooth, compact-parallel connection, for EVERY original E. -/
theorem actualGlobalCanonicalReference_satisfies :
    CanonicalAmbientFramedReference G E (actualGlobalCanonicalReference G E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨actualGlobalCanonicalReference_SU2 G E,
    actualGlobalCanonicalReference_smooth G E,
    actualGlobalCanonicalReference_compact_parallel G E⟩

theorem exists_canonicalAmbientFramedReference :
    ∃ B : ASDReference.AmbientConnection E, CanonicalAmbientFramedReference G E B :=
  ⟨actualGlobalCanonicalReference G E, actualGlobalCanonicalReference_satisfies G E⟩

/-- A separate property of the constructed reference on every ORIGINAL end
slice, including zero. It is not inferred for all canonical references merely
from the compact-collar predicate. -/
def OriginalEndTangentialTrace (B : ASDReference.AmbientConnection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (∀ (t : EndTime) (s : UnitS3) (a : TangentSpace (𝓡 3) s) (v : SU2Model),
      B (fun x => E.outer.symmL ℂ x v) (outerEnd d (s, t))
        (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d true t) s a) = 0) ∧
    (∀ (t : EndTime) (s : UnitS3) (a : TangentSpace (𝓡 3) s) (v : SU2Model),
      B (fun x => E.inner.symmL ℂ x v) (innerEndMap d (s, t))
        (mfderiv (𝓡 3) (𝓡 4) (actualOriginalEndSlice d false t) s a) = 0)

theorem actualGlobalCanonicalReference_originalEndTangentialTrace :
    OriginalEndTangentialTrace G E (actualGlobalCanonicalReference G E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨actualGlobalCanonicalReference_outerTrace G E,
    actualGlobalCanonicalReference_innerTrace G E⟩

/-- The actual simultaneous constructor retains the same E, native reference
and all original times and tangents; no endpoint or collar is replaced. -/
theorem exists_canonicalAmbientFramedReference_with_originalTraces :
    ∃ B : ASDReference.AmbientConnection E,
      CanonicalAmbientFramedReference G E B ∧ OriginalEndTangentialTrace G E B :=
  ⟨actualGlobalCanonicalReference G E, actualGlobalCanonicalReference_satisfies G E,
    actualGlobalCanonicalReference_originalEndTangentialTrace G E⟩

/-- The SAME old B is retained. The compact-frame comparison was proved from
its old native parallelism and metric/determinant compatibility, including
an actual ambient germ at time zero. -/
theorem originalAmbientFramedReference_implies_canonical
    (B : ASDReference.AmbientConnection E) (hB : AmbientFramedReference E B) :
    CanonicalAmbientFramedReference G E B := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨hB.1, hB.2.1, actualAmbientFramedReference_compactCanonicalParallel G E B hB⟩

/-- On the actual previously exhibited admissible witness, the new constructor
exists while the old bulk requirement is impossible. The predicates are not
silently identified. This does not substitute Ebad for a fixed E in a proof. -/
theorem actualCanonicalCorrection_not_converse :
    ∃ B : ASDReference.AmbientConnection (actualScaledFramedSU2Bundle G E),
      CanonicalAmbientFramedReference G (actualScaledFramedSU2Bundle G E) B ∧
        ¬ AmbientFramedReference (actualScaledFramedSU2Bundle G E) B := by
  obtain ⟨B, hB⟩ := exists_canonicalAmbientFramedReference G (actualScaledFramedSU2Bundle G E)
  refine ⟨B, hB, ?_⟩
  intro hold
  exact actualScaledFramedSU2Bundle_noAmbientFramedReference G E ⟨B, hold⟩

/-- All original characteristic-reference quantifiers and the original
reduction antecedent remain literal. Only the new bulk predicate is used. -/
def CanonicalCharacteristicReferenceExistenceGoal (R : ASDReference.NormalReduction E) : Prop :=
  ReductionEndCondition E R →
    ∃ (H : ReducedLineGeometry E R) (F : ReducedBoundaryFraming E H)
      (B : ASDReference.AmbientConnection E) (b : ReducedConnection E H),
      CanonicalAmbientFramedReference G E B ∧ ReducedFramedReference E H F b

/-- The original curvature functions and numerical normalizations are retained
without rounding or a caller-supplied target integer. This remains a goal. -/
def CanonicalCharacteristicIntegralityGoal (R : ASDReference.NormalReduction E) : Prop :=
  ∀ (H : ReducedLineGeometry E R) (F : ReducedBoundaryFraming E H)
    (B : ASDReference.AmbientConnection E) (b : ReducedConnection E H),
    ReductionEndCondition E R → CanonicalAmbientFramedReference G E B →
    ReducedFramedReference E H F b → KIntegrable E B ∧ LIntegrable E H b ∧
      ∃ k l : ℤ, ambientRealK E B = (k : ℝ) ∧ surfaceRealL E H b = (l : ℝ)

/-- All original independently supplied H1/H2 and F1/F2 remain quantified.
There is no promotion of the selected flat reduced-line construction. -/
def CanonicalCharacteristicIndependenceGoal (R : ASDReference.NormalReduction E) : Prop :=
  ∀ (H1 H2 : ReducedLineGeometry E R)
    (F1 : ReducedBoundaryFraming E H1) (F2 : ReducedBoundaryFraming E H2)
    (B1 B2 : ASDReference.AmbientConnection E)
    (b1 : ReducedConnection E H1) (b2 : ReducedConnection E H2),
    ReductionEndCondition E R → CanonicalAmbientFramedReference G E B1 →
    CanonicalAmbientFramedReference G E B2 →
    ReducedFramedReference E H1 F1 b1 → ReducedFramedReference E H2 F2 b2 →
    KIntegrable E B1 → KIntegrable E B2 → LIntegrable E H1 b1 → LIntegrable E H2 b2 →
      ambientRealK E B1 = ambientRealK E B2 ∧ surfaceRealL E H1 b1 = surfaceRealL E H2 b2

/-- One-way existence crosswalk, preserving every actual witness. -/
theorem original_characteristicExistence_implies_canonical
    (R : ASDReference.NormalReduction E) (h : CharacteristicReferenceExistenceGoal E R) :
    CanonicalCharacteristicReferenceExistenceGoal G E R := by
  intro hR
  obtain ⟨H, F, B, b, hB, hb⟩ := h hR
  exact ⟨H, F, B, b, originalAmbientFramedReference_implies_canonical G E B hB, hb⟩

/-- A future proof for the enlarged canonical reference class would imply the
old conditional integrality statement, with the identical integral values. -/
theorem canonical_characteristicIntegrality_implies_original
    (R : ASDReference.NormalReduction E) (h : CanonicalCharacteristicIntegralityGoal G E R) :
    CharacteristicIntegralityGoal E R := by
  intro H F B b hR hB hb
  exact h H F B b hR (originalAmbientFramedReference_implies_canonical G E B hB) hb

/-- The same one-way restriction for all original reference pairs and all
independently quantified reduced-line geometries and boundary framings. -/
theorem canonical_characteristicIndependence_implies_original
    (R : ASDReference.NormalReduction E) (h : CanonicalCharacteristicIndependenceGoal G E R) :
    CharacteristicIndependenceGoal E R := by
  intro H1 H2 F1 F2 B1 B2 b1 b2 hR hB1 hB2 hb1 hb2 hK1 hK2 hL1 hL2
  exact h H1 H2 F1 F2 B1 B2 b1 b2 hR
    (originalAmbientFramedReference_implies_canonical G E B1 hB1)
    (originalAmbientFramedReference_implies_canonical G E B2 hB2)
    hb1 hb2 hK1 hK2 hL1 hL2

end KnotHolonomy.ContractRevision20261027.CanonicalAmbientReferenceEpoch20261027
end
end

/- BEGIN EXACT BODY 13: KnotHolonomy.ContractRevision20261027.NativeActualGenericCanonicalCharacteristicReference -/
section

/-!
Actual joint reference construction in the EXPLICIT canonical bulk epoch,
for every original E and every original R with the original end condition.
The same original reduced-line predicate is satisfied by the genuinely
constructed H/F/b; the canonical bulk reference is the already constructed
native connection on the SAME original E. All original end times are retained.

The old AmbientFramedReference and old existence goal remain unchanged, and
the verified obstruction to their universal construction is not removed by
this separate-epoch result. Integrality, all-reference independence, actual
ambient characteristic/Euler, and global completion are not claimed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedBoundaryFraming
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedGlobalConnection
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedFramedReference
open KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientGlobalReference
open KnotHolonomy.ContractRevision20261027.CanonicalAmbientReferenceEpoch20261027

namespace KnotHolonomy.ContractRevision20261027.NativeActualGenericCanonicalCharacteristicReference
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

/-- Every witness is the actual same-bundle/same-reduction construction. -/
theorem actualGenericCanonicalCharacteristicReferenceExists :
    CanonicalCharacteristicReferenceExistenceGoal G E R := by
  intro hR
  exact ⟨actualGenericReducedLineGeometry G E R,
    actualGenericReducedBoundaryFraming G E R hR,
    actualGlobalCanonicalReference G E,
    actualGenericReducedGlobalConnection G E R hR,
    actualGlobalCanonicalReference_satisfies G E,
    actualGenericReducedGlobalConnection_framed G E R hR⟩

/-- The bulk trace statement retains all original nonnegative times including
zero, simultaneously with the SAME constructed reduced reference. It is a
property of these actual witnesses, not an assumption about every reference. -/
theorem actualGenericCanonicalCharacteristicReference_with_originalTraces
    (hR : ReductionEndCondition E R) :
    CanonicalAmbientFramedReference G E (actualGlobalCanonicalReference G E) ∧
      ReducedFramedReference E (actualGenericReducedLineGeometry G E R)
        (actualGenericReducedBoundaryFraming G E R hR)
        (actualGenericReducedGlobalConnection G E R hR) ∧
      OriginalEndTangentialTrace G E (actualGlobalCanonicalReference G E) :=
  ⟨actualGlobalCanonicalReference_satisfies G E,
    actualGenericReducedGlobalConnection_framed G E R hR,
    actualGlobalCanonicalReference_originalEndTangentialTrace G E⟩

end KnotHolonomy.ContractRevision20261027.NativeActualGenericCanonicalCharacteristicReference
end
end

/- BEGIN EXACT BODY 14: KnotHolonomy.ContractRevision20261027.NativeActualCanonicalCharacteristicAnalyticSupply -/
section

/-!
Supply BOTH ORIGINAL characteristic-integrability obligations on the SAME
already constructed joint references, for every original E and R satisfying
the original reduction end condition. The canonical bulk predicate belongs
to the explicit separate UNADOPTED epoch; the old predicate is unchanged.
No desired integrability hypothesis is introduced. The actual original
K/L integrals, their signs, coefficients, measures and quantifiers are kept.
This supplies analytic inputs, not integer outputs or reference independence.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCharacteristicIntegrability
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalReducedIntegrability
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedLineGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedBoundaryFraming
open KnotHolonomy.ContractRevision20261027.NativeActualGenericReducedGlobalConnection
open KnotHolonomy.ContractRevision20261027.NativeActualCanonicalAmbientGlobalReference
open KnotHolonomy.ContractRevision20261027.NativeActualGenericCanonicalCharacteristicReference
open KnotHolonomy.ContractRevision20261027.CanonicalAmbientReferenceEpoch20261027

namespace KnotHolonomy.ContractRevision20261027.NativeActualCanonicalCharacteristicAnalyticSupply

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- Every reference in the explicit canonical epoch satisfies the ORIGINAL
KIntegrable predicate, supplied from its original smooth SU2 native laws. -/
theorem actualCanonicalAmbientReference_KIntegrable
    (B : AmbientConnection E) (hB : CanonicalAmbientFramedReference G E B) :
    KIntegrable E B :=
  actualAmbientSmoothSU2_KIntegrable G E B hB.2.1 hB.1

/-- The all-H/F/B/b analytic conjuncts, with the original full quantifiers. -/
theorem actualCanonicalCharacteristicReferences_integrable
    (R : NormalReduction E) (H : ReducedLineGeometry E R) (F : ReducedBoundaryFraming E H)
    (B : AmbientConnection E) (b : ReducedConnection E H)
    (hB : CanonicalAmbientFramedReference G E B) (hb : ReducedFramedReference E H F b) :
    KIntegrable E B ∧ LIntegrable E H b :=
  ⟨actualCanonicalAmbientReference_KIntegrable G E B hB,
    actualOriginalFramedReducedReference_LIntegrable G E R H b F hb⟩

/-- Actual simultaneous construction plus actual BOTH original integrability
outputs. Every component uses precisely the already constructed H/F/B/b;
the original end trace retains every original nonnegative time, including 0. -/
theorem actualGenericCanonicalCharacteristicReference_with_integrability
    (R : NormalReduction E) (hR : ReductionEndCondition E R) :
    CanonicalAmbientFramedReference G E (actualGlobalCanonicalReference G E) ∧
      ReducedFramedReference E (actualGenericReducedLineGeometry G E R)
        (actualGenericReducedBoundaryFraming G E R hR)
        (actualGenericReducedGlobalConnection G E R hR) ∧
      OriginalEndTangentialTrace G E (actualGlobalCanonicalReference G E) ∧
      KIntegrable E (actualGlobalCanonicalReference G E) ∧
      LIntegrable E (actualGenericReducedLineGeometry G E R)
        (actualGenericReducedGlobalConnection G E R hR) := by
  have h := actualGenericCanonicalCharacteristicReference_with_originalTraces G E R hR
  exact ⟨h.1, h.2.1, h.2.2,
    actualCanonicalAmbientReference_KIntegrable G E _ h.1,
    actualGenericReducedGlobalConnection_LIntegrable G E R hR⟩

end KnotHolonomy.ContractRevision20261027.NativeActualCanonicalCharacteristicAnalyticSupply
end
end
