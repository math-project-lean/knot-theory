import KnotHolonomy.Dots.Development.GaugeGeometry.NativeChartFrame
import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalPoincare

/-!
# Native covariant closedness in genuine flat bundle charts

This consumes the already constructed local-system connection and actual coordinate
bundle form. The coordinate derivative symmetry is derived from vanishing of the
native exterior derivative; no coordinate closedness hypothesis is substituted.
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

/-- Actual coordinate coefficient evaluation agrees as a genuine chart germ
with contraction by the native commuting coordinate field. -/
theorem coordinateBundleForm_chartField_eventuallyEq (i : ι) (a : M)
    (B : (p : M) → TangentSpace I p →L[ℝ] Z.Fiber p)
    {x : E} (hx : x ∈ (extChartAt I a).target) (w : E) :
    (fun y => coordinateBundleForm I Z i B (extChartAt I a).symm y w) =ᶠ[𝓝 x]
      (fun y => sectionCoordinate Z i (fun p => B p (nativeChartCoordinateField I a w p))
        ((extChartAt I a).symm y)) := by
  filter_upwards [(isOpen_extChartAt_target (I := I) a).mem_nhds hx] with y hy
  simp only [coordinateBundleForm_apply, sectionCoordinate_apply,
    nativeChartCoordinateField_inverseChart I a w hy]

/-- Genuine first derivative of the existing coordinate form equals the
native derivative of contraction with an actual coordinate vector field. -/
theorem coordinateBundleForm_fderiv_chartField
    (hZ : ∀ (i j : ι) (p : M), p ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ q in 𝓝 p, Z.coordChange i j q = Z.coordChange i j p)
    (i : ι) (a : M) (B : (p : M) → TangentSpace I p →L[ℝ] Z.Fiber p)
    (hB : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, B z.proj z.2⟩ : Z.TotalSpace)))
    {x : E} (hx : x ∈ (extChartAt I a).target)
    (hi : (extChartAt I a).symm x ∈ Z.baseSet i)
    (hC : DifferentiableAt ℝ (coordinateBundleForm I Z i B (extChartAt I a).symm) x)
    (u w : E) :
    fderiv ℝ (coordinateBundleForm I Z i B (extChartAt I a).symm) x u w =
      Z.coordChange (Z.indexAt ((extChartAt I a).symm x)) i ((extChartAt I a).symm x)
        (coreChartConnection I Z (fun p => B p (nativeChartCoordinateField I a w p))
          ((extChartAt I a).symm x) (nativeChartCoordinateField I a u ((extChartAt I a).symm x))) := by
  have hφ : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I a).symm x :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := I) a).mem_nhds hx)).mdifferentiableAt (by simp)
  have hs := nativeOneForm_apply_mdifferentiableAt B hB
    ((nativeChartCoordinateField_contMDiffAt I a w ((extChartAt I a).map_target hx)).mdifferentiableAt (by norm_num))
  have hd := coordinateBundleDerivative_eq_fderiv I Z hZ i (extChartAt I a).symm
    (fun p => B p (nativeChartCoordinateField I a w p)) hi hs hφ u
  have he := coordinateBundleForm_chartField_eventuallyEq I Z i a B hx w
  rw [← he.fderiv_eq] at hd
  have hc : fderiv ℝ (fun y => coordinateBundleForm I Z i B (extChartAt I a).symm y w) x u =
      fderiv ℝ (coordinateBundleForm I Z i B (extChartAt I a).symm) x u w := by
    rw [fderiv_clm_apply hC (differentiableAt_const w)]
    simp
  rw [hc] at hd
  simpa only [coordinateBundleDerivative, nativeChartCoordinateField_inverseChart I a u hx] using hd.symm

/-- The actual native exterior derivative is the ordinary alternating
coordinate derivative in the existing parallel bundle chart. -/
theorem nativeCovariantExteriorDerivative_flat_chart
    (hZ : ∀ (i j : ι) (p : M), p ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ q in 𝓝 p, Z.coordChange i j q = Z.coordChange i j p)
    (i : ι) (a : M) (B : (p : M) → TangentSpace I p →L[ℝ] Z.Fiber p)
    (hB : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, B z.proj z.2⟩ : Z.TotalSpace)))
    {x : E} (hx : x ∈ (extChartAt I a).target)
    (hi : (extChartAt I a).symm x ∈ Z.baseSet i)
    (hC : DifferentiableAt ℝ (coordinateBundleForm I Z i B (extChartAt I a).symm) x)
    (u w : E) :
    Z.coordChange (Z.indexAt ((extChartAt I a).symm x)) i ((extChartAt I a).symm x)
      (nativeCovariantExteriorDerivative (coreChartConnection I Z) B hB ((extChartAt I a).symm x)
        (nativeChartCoordinateField I a u ((extChartAt I a).symm x))
        (nativeChartCoordinateField I a w ((extChartAt I a).symm x))) =
      fderiv ℝ (coordinateBundleForm I Z i B (extChartAt I a).symm) x u w -
        fderiv ℝ (coordinateBundleForm I Z i B (extChartAt I a).symm) x w u := by
  rw [nativeCovariantExteriorDerivative_apply (coreChartConnection I Z) B hB
    ((nativeChartCoordinateField_contMDiffAt I a u ((extChartAt I a).map_target hx)).mdifferentiableAt (by norm_num))
    ((nativeChartCoordinateField_contMDiffAt I a w ((extChartAt I a).map_target hx)).mdifferentiableAt (by norm_num)),
    nativeChartCoordinateField_mlieBracket I a u w ((extChartAt I a).map_target hx)]
  simp only [map_zero, sub_zero, map_sub]
  rw [← coordinateBundleForm_fderiv_chartField I Z hZ i a B hB hx hi hC u w,
    ← coordinateBundleForm_fderiv_chartField I Z hZ i a B hB hx hi hC w u]

/-- Actual native closedness implies the literal coordinate symmetry needed
by the already constructed Bochner-segment Poincare primitive. -/
theorem coordinateBundleForm_symmetric_of_native_closed
    (hZ : ∀ (i j : ι) (p : M), p ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ q in 𝓝 p, Z.coordChange i j q = Z.coordChange i j p)
    (i : ι) (a : M) (B : (p : M) → TangentSpace I p →L[ℝ] Z.Fiber p)
    (hB : MDifferentiable I.tangent (I.prod 𝓘(ℝ, F))
      (fun z : TangentBundle I M => (⟨z.proj, B z.proj z.2⟩ : Z.TotalSpace)))
    {x : E} (hx : x ∈ (extChartAt I a).target)
    (hi : (extChartAt I a).symm x ∈ Z.baseSet i)
    (hC : DifferentiableAt ℝ (coordinateBundleForm I Z i B (extChartAt I a).symm) x)
    (hclosed : nativeCovariantExteriorDerivative (coreChartConnection I Z) B hB
      ((extChartAt I a).symm x) = 0) (u w : E) :
    fderiv ℝ (coordinateBundleForm I Z i B (extChartAt I a).symm) x u w =
      fderiv ℝ (coordinateBundleForm I Z i B (extChartAt I a).symm) x w u := by
  have hc := nativeCovariantExteriorDerivative_flat_chart I Z hZ i a B hB hx hi hC u w
  rw [hclosed] at hc
  simp only [zero_apply, map_zero] at hc
  exact sub_eq_zero.mp hc.symm

end KnotHolonomy.Dots.Development.GaugeGeometry
