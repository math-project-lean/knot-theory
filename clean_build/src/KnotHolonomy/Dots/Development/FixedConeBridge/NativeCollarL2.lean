import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission

/-!
Native global coefficient bounds and actual patched-cone L2 admission.
The bounded longitudinal coefficient is supplied from geometric smoothness;
no coefficient bound, L2 condition, or domain conclusion is an input.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

/-- Smooth actual zero-residue coefficients are globally bounded in the native
physical cone norm. Compactness is used only on the true regular exterior. -/
theorem native_zeroAngular_global_bound (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (B : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hB : ∀ p v, B p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => B z.proj z.2))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K B 0 beta R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Complement K,
      ‖fieldCoordinates K nu z₀
        (smoothNativeField K (nativeMatrixExtended K B hB hreg)) p‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := regularLongitudeCoefficient_bounded K beta hbeta
  let r := min R (innerRadius K)
  have hr : 0 < r := lt_min hR (innerRadius_pos K)
  have hri : r ≤ innerRadius K := min_le_right _ _
  have hrR : r ≤ R := min_le_left _ _
  have hrt : r ≤ tubeRadius K :=
    hri.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  apply smoothNativeField_global_bound K hnu.ne' z₀
    (nativeMatrixExtended K B hB hreg) hr hrt C
  intro p hp
  obtain ⟨hpt, hpr⟩ := (mem_complementTubeBall_iff K hrt p).mp hp
  let x := nativeTubeSourceOfPoint K p hpt
  have hxr : ‖x.1.2‖ < r := hpr
  have hxR : ‖x.1.2‖ < R := hxr.trans_le hrR
  have hxi : ‖x.1.2‖ ≤ innerRadius K := hxr.le.trans hri
  have he := native_zeroAngular_norm K hnu z₀ B hB hreg beta R hcollar x hxR hxi
  have hp' : nativeTubeParam K x = p := nativeTubeParam_sourceOfPoint K p hpt
  rw [hp'] at he
  exact he.le.trans (hC x.1.1)

/-- Actual global native L2 admission follows from the supplied smooth collar
data and finite patched-cone volume; it is not assumed. -/
theorem native_zeroAngular_memL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (B : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hB : ∀ p v, B p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => B z.proj z.2))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K B 0 beta R) :
    NativeMemL2 K nu z₀
      (smoothNativeField K (nativeMatrixExtended K B hB hreg)) := by
  let := patchedConeMeasure_isFinite K hnu
  obtain ⟨C, _, hC⟩ :=
    native_zeroAngular_global_bound K hnu z₀ B hB hreg beta hbeta R hR hcollar
  exact MemLp.of_bound
    (smoothNativeField_coordinates_continuous K hnu.ne' z₀
      (nativeMatrixExtended K B hB hreg)).aestronglyMeasurable C
    (Eventually.of_forall hC)

/-- The actual connection difference, with its range and smoothness proved
from the two supplied actual forms. -/
def nativeDifferenceExtended (K : Representative)
    (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) (hA' : ∀ p v, A' p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2)) :
    SmoothExtended K :=
  nativeMatrixExtended K (A - A') (fun p v => su2.sub_mem (hA p v) (hA' p v))
    (hreg.sub hreg')

/-- The complete actual connection difference is globally bounded in the
physical norm, with the bound supplied by the two smooth normal forms. -/
theorem native_sameHolonomy_difference_global_bound (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) (hA' : ∀ p v, A' p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))
    (omega : ℝ)
    (beta beta' : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (hbeta' : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta' z.proj z.2))
    (R : ℝ) (hR : 0 < R)
    (hcollar : NativeCollarNormalForm K A omega beta R)
    (hcollar' : NativeCollarNormalForm K A' omega beta' R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Complement K,
      ‖fieldCoordinates K nu z₀
        (smoothNativeField K (nativeDifferenceExtended K A A' hA hA' hreg hreg')) p‖ ≤ C :=
  native_zeroAngular_global_bound K hnu z₀ (A - A') _ _ (beta - beta') (hbeta.sub hbeta') R hR
    (nativeCollarNormalForm_sub_same_holonomy K A A' omega beta beta' R hcollar hcollar')

/-- Equal real holonomy yields actual native L2 admission of the connection
difference on every fixed positive cone, without rational compatibility. -/
theorem native_sameHolonomy_difference_memL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) (hA' : ∀ p v, A' p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))
    (omega : ℝ)
    (beta beta' : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (hbeta' : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta' z.proj z.2))
    (R : ℝ) (hR : 0 < R)
    (hcollar : NativeCollarNormalForm K A omega beta R)
    (hcollar' : NativeCollarNormalForm K A' omega beta' R) :
    NativeMemL2 K nu z₀
      (smoothNativeField K (nativeDifferenceExtended K A A' hA hA' hreg hreg')) :=
  native_zeroAngular_memL2 K hnu z₀ (A - A') _ _ (beta - beta') (hbeta.sub hbeta') R hR
    (nativeCollarNormalForm_sub_same_holonomy K A A' omega beta beta' R hcollar hcollar')

end KnotHolonomy.Dots.Development.FixedConeBridge
