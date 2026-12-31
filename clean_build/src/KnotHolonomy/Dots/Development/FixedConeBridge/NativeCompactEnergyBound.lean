import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactEnergyIntegral

/-!
# Finite original graph energy in the native inner collar

This module integrates the proved differential formula, with all integrability
supplied by the unchanged native compact core. The explicit support condition
is the genuine local one used before applying a constructed radial cutoff.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

private theorem integral_neg_add_sub_of_integrable {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {f g h : X → ℝ}
    (hf : Integrable f mu) (hg : Integrable g mu) (hh : Integrable h mu) :
    (∫ p, -f p + g p - h p ∂mu) =
      -(∫ p, f p ∂mu) + (∫ p, g p ∂mu) - (∫ p, h p ∂mu) := by
  rw [integral_sub (f := fun p => -f p + g p) (g := h) (hf.neg.add hg) hh,
    integral_add (f := fun p => -f p) (g := g) hf.neg hg, integral_neg]

set_option maxHeartbeats 800000 in
/-- The actual native compact Hessian energy is the sum of the longitudinal,
radial and correctly rotated angular covariant energies in the inner collar. -/
theorem nativeCompact_reference_energy_identity (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)))
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) :
    let B := nativeConeExtendedHessian K hnu.ne' z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
    (∫ p, ‖fieldCoordinates K nu z₀ (smoothNativeField K (B u)) p‖^2 ∂patchedConeMeasure K nu) =
      (∫ p, ‖nativeCompactCollarDerivative K nu omega u 0 p‖^2 ∂patchedConeMeasure K nu) +
      (∫ p, ‖nativeCompactCollarDerivative K nu omega u 1 p‖^2 ∂patchedConeMeasure K nu) +
      (∫ p, ‖nativeCompactCollarAngular K nu omega u p‖^2 ∂patchedConeMeasure K nu) := by
  let B := nativeConeExtendedHessian K hnu.ne' z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
  let C := fun v : SmoothExtended K => fieldCoordinates K nu z₀ (smoothNativeField K v)
  let T := nativeCompactCollarDerivative K nu omega u
  let Q := nativeCompactCollarAngular K nu omega u
  let G := nativeCompactGradientEnergy K nu z₀ omega u
  let H := nativeCompactGradientPairing K hnu.ne' z₀ omega u
  let mu := patchedConeMeasure K nu
  let : IsFiniteMeasure mu := patchedConeMeasure_isFinite K hnu
  have hT (i : Fin 3) : Integrable (fun p => ‖T i p‖^2) mu := by
    have hLp : MemLp (T i) 2 mu :=
      (nativeCompactCollarDerivative_contMDiff K nu omega u i).continuous.memLp_of_hasCompactSupport
        (nativeCompactCollarDerivative_hasCompactSupport K hnu.ne' z₀ omega u hu i)
    exact hLp.norm.integrable_sq
  have hQ : Integrable (fun p => ‖Q p‖^2) mu := by
    have hLp : MemLp Q 2 mu :=
      (nativeCompactCollarAngular_contMDiff K nu omega u).continuous.memLp_of_hasCompactSupport
        (nativeCompactCollarAngular_hasCompactSupport K hnu.ne' z₀ omega u hu)
    exact hLp.norm.integrable_sq
  have hgrad := nativeCompactGradient_integral K hnu z₀ omega u hu
  have hH : Integrable H mu := hgrad.2.1
  have hGid : (∫ p, G p ∂mu) = ∑ i : Fin 3, ∫ p, ‖T i p‖^2 ∂mu := by
    calc
      _ = ∫ p, ∑ i : Fin 3, ‖T i p‖^2 ∂mu := by
        apply integral_congr_ae
        exact Eventually.of_forall (nativeCompactGradientEnergy_eq_sum K hnu z₀ omega u hinner)
      _ = _ := integral_finsetSum _ (fun i _ => hT i)
  have hpair : (∫ p, ⟪C u p, C (B (B u)) p⟫_ℝ ∂mu) =
      -(∫ p, H p ∂mu) + (∫ p, ‖Q p‖^2 ∂mu) - (∫ p, ‖T 2 p‖^2 ∂mu) := by
    calc
      _ = ∫ p, -H p + ‖Q p‖^2 - ‖T 2 p‖^2 ∂mu := by
        apply integral_congr_ae
        exact Eventually.of_forall (nativeCompact_pairing_energy K hnu z₀ omega u hinner)
      _ = _ := integral_neg_add_sub_of_integrable hH hQ (hT 2)
  have hGreen := hgrad.2.2
  change (∫ p, G p ∂mu) = -(∫ p, H p ∂mu) at hGreen
  rw [hGid, Fin.sum_univ_three] at hGreen
  have hB := nativeHessian_compact_squared_pairing K hnu z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) u hu
  change (∫ p, ‖C (B u) p‖^2 ∂mu) = _
  calc
    _ = ∫ p, ⟪C u p, C (B (B u)) p⟫_ℝ ∂mu := hB.2.2
    _ = -(∫ p, H p ∂mu) + (∫ p, ‖Q p‖^2 ∂mu) - (∫ p, ‖T 2 p‖^2 ∂mu) := hpair
    _ = _ := by
      change _ = (∫ p, ‖T 0 p‖^2 ∂mu) + (∫ p, ‖T 1 p‖^2 ∂mu) + (∫ p, ‖Q p‖^2 ∂mu)
      linarith

/-- The actual moving-frame angular derivative, including J/r, is controlled
by the original compact native Hessian energy on genuine inner-supported input. -/
theorem nativeCompact_reference_angular_energy_le (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)))
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) :
    let B := nativeConeExtendedHessian K hnu.ne' z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
    (∫ p, ‖nativeCompactCollarAngular K nu omega u p‖^2 ∂patchedConeMeasure K nu) ≤
      ∫ p, ‖fieldCoordinates K nu z₀ (smoothNativeField K (B u)) p‖^2 ∂patchedConeMeasure K nu := by
  dsimp only
  rw [nativeCompact_reference_energy_identity K hnu z₀ omega u hu hinner]
  have h0 : 0 ≤ (∫ p, ‖nativeCompactCollarDerivative K nu omega u 0 p‖^2 ∂patchedConeMeasure K nu) :=
    integral_nonneg
    (fun p => sq_nonneg ‖nativeCompactCollarDerivative K nu omega u 0 p‖)
  have h1 : 0 ≤ (∫ p, ‖nativeCompactCollarDerivative K nu omega u 1 p‖^2 ∂patchedConeMeasure K nu) :=
    integral_nonneg
    (fun p => sq_nonneg ‖nativeCompactCollarDerivative K nu omega u 1 p‖)
  linarith

end KnotHolonomy.Dots.Development.FixedConeBridge
