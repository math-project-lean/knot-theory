import Pro002V004.OriginalSignedEndCoefficientAlgebra
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Pro002V004.OriginalEndNativeDualColumns
import Pro002V004.OriginalCompactLocalTensorReturn
import Pro002Resume.OriginalEndRegionSmoothFrame
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth

/- V004 source unit: OriginalBoundaryCompactStripCoefficients -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open Pro002V004.OriginalSignedEndCoefficientAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalBoundaryCompactStripCoefficients

/-- Reading the value of a smooth section of the actual trivial boundary
color bundle preserves its native smoothness. -/
theorem same_trivial_boundary_section_has_its_smooth_value
    {K : Representative} (f : KnotHolonomy.Family.KnotComplement.Complement K →
      SU2HilbertTrace.HilbertSU2)
    (hf : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,SU2HilbertTrace.HilbertSU2)) ∞
      (fun b => (⟨b,f b⟩ : TotalSpace SU2HilbertTrace.HilbertSU2
        (Trivial (KnotHolonomy.Family.KnotComplement.Complement K) SU2HilbertTrace.HilbertSU2)))) :
    ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ f := by
  intro b
  exact ((Bundle.contMDiffAt_totalSpace (IB := 𝓡 3)
    (F := SU2HilbertTrace.HilbertSU2)
    (E := Trivial (KnotHolonomy.Family.KnotComplement.Complement K)
      SU2HilbertTrace.HilbertSU2)).mp (hf b)).2

/-- The original boundary compact core uses exactly these four smooth
coefficient functions in its HasCompactSupport predicate. -/
theorem same_original_smooth_boundary_field_has_smooth_coordinates
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (u : FixedCone.SmoothExtended K) :
    ContMDiff (𝓡 3) 𝓘(ℝ,SU2OneForm.RealForm) ∞
      (FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u)) := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ (fun b => u.1 b) :=
    same_trivial_boundary_section_has_its_smooth_value _ u.1.contMDiff
  have hs (j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun b => u.2 b (SphereIntegration.patchedConeFrame K nu z₀ b j)) := by
    have hBundle := u.2.contMDiff.clm_bundle_apply
      (SphereIntegration.patchedConeFrame_contMDiff K hnu z₀ j)
    exact same_trivial_boundary_section_has_its_smooth_value _ hBundle
  have hi (i : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun b => FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u) b i) := by
    fin_cases i
    · exact h0
    · exact hs 0
    · exact hs 1
    · exact hs 2
  have hvec : ContMDiff (𝓡 3) 𝓘(ℝ,Fin 4 → SU2HilbertTrace.HilbertSU2) ∞
      (fun b i => FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u) b i) :=
    contMDiff_pi_space.mpr hi
  exact PiLp.contDiff_toLp.contMDiff.comp hvec

/-- The same literal boundary coordinates determine the full original
smooth scalar-plus-one-form field. The original reconstruction is used. -/
theorem same_original_boundary_coordinates_determine_the_smooth_field
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    {u v : FixedCone.SmoothExtended K}
    (h : FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u) =
      FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K v)) : u = v := by
  have hPoint (b : KnotHolonomy.Family.KnotComplement.Complement K) :
      FixedCone.smoothNativeField K u b = FixedCone.smoothNativeField K v b := by
    have hb := congrArg (FixedCone.fiberReconstruct K nu z₀ b) (congrFun h b)
    change FixedCone.fiberReconstruct K nu z₀ b
        (FixedCone.fiberCoordinates K nu z₀ b (FixedCone.smoothNativeField K u b)) =
      FixedCone.fiberReconstruct K nu z₀ b
        (FixedCone.fiberCoordinates K nu z₀ b (FixedCone.smoothNativeField K v b)) at hb
    simpa only [FixedCone.fiberReconstruct_coordinates K hnu] using hb
  apply Prod.ext
  · apply DFunLike.ext
    intro b
    exact congrArg Prod.fst (hPoint b)
  · apply DFunLike.ext
    intro b
    exact congrArg Prod.snd (hPoint b)

/-- Scalar multiplication preserves the actual four boundary coordinates. -/
theorem same_original_boundary_coordinates_smul
    (K : Representative) (nu : ℝ) (z₀ : Circle) (a : ℝ)
    (u : FixedCone.SmoothExtended K) (b : KnotHolonomy.Family.KnotComplement.Complement K) :
    FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K (a • u)) b =
      a • FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u) b := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The actual signed slice of a lifted original compact boundary vector is
the same original vector with its literal time multiplier. Coordinate
faithfulness is proved using the unchanged boundary reconstruction. -/
theorem same_signed_boundary_coordinates_recover_the_original_field
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (sigma : ℝ) (hSign : sigma = 1 ∨ sigma = -1) (c : ℝ)
    (u f : FixedCone.SmoothExtended K)
    (hCoordinates : ∀ b,
      FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K f) b =
        c • temporalSignedRead sigma
          (FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u) b)) :
    (sigma • f.1,f.2) = c • u := by
  apply same_original_boundary_coordinates_determine_the_smooth_field K hnu z₀
  funext b
  have hSigned : FixedCone.fieldCoordinates K nu z₀
      (FixedCone.smoothNativeField K (sigma • f.1,f.2)) b =
      temporalSignedRead sigma
        (FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K f) b) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  rw [hSigned,hCoordinates]
  change (temporalSignedLinear sigma)
      (c • temporalSignedRead sigma
        (FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u) b)) = _
  rw [map_smul]
  change c • temporalSignedRead sigma (temporalSignedRead sigma
      (FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u) b)) = _
  rw [temporalSignedRead_involution sigma hSign]
  exact (same_original_boundary_coordinates_smul K nu z₀ c u b).symm

/-- The actual rank-one cylinder coefficient used for the reverse native
return: the original compact boundary core, temporal sign and one fixed
smooth time cutoff. -/
def sameCompactStripCoefficients (K : Representative) (nu : ℝ) (z₀ : Circle)
    (σ : ℝ) (u : FixedCone.SmoothExtended K) (η : ℝ → ℝ)
    (x : KnotHolonomy.Family.KnotComplement.Complement K × ↥Completion.PositiveTime) :
    PiLp 2 (fun _ : Fin 1 → Fin 4 => SU2HilbertTrace.HilbertSU2) :=
  WithLp.toLp 2 (fun α => η x.2.val •
    temporalSignedRead σ
      (FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u) x.1) (α 0))

/-- This is a concrete compact coefficient supplier for every vector in the
same original boundary core. The compact set is inside the actual boundary
Complement, so its physical lift is admitted by the original compact core
return. Uniform estimates still use the common completed strip cover. -/
theorem same_original_compact_boundary_core_has_its_smooth_compact_strip_coefficients
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (σ : ℝ)
    (u : FixedCone.compactSmoothCore K nu z₀) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (J : Set ↥Completion.PositiveTime) (hJ : IsCompact J)
    (hZero : ∀ t : ↥Completion.PositiveTime, t ∉ J → η t.val = 0) :
    let f := FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u.val)
    let C := tsupport f ×ˢ J
    ContMDiff Completion.ambientEndModel
      𝓘(ℝ,PiLp 2 (fun _ : Fin 1 → Fin 4 => SU2HilbertTrace.HilbertSU2)) ∞
      (sameCompactStripCoefficients K nu z₀ σ u.val η) ∧
    IsCompact C ∧
    (∀ x ∉ C, sameCompactStripCoefficients K nu z₀ σ u.val η x = 0) := by
  intro f C
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ,SU2OneForm.RealForm) ∞ f :=
    same_original_smooth_boundary_field_has_smooth_coordinates K hnu z₀ u.val
  let L : SU2OneForm.RealForm →L[ℝ] SU2OneForm.RealForm :=
    (temporalSignedLinear σ).toContinuousLinearMap
  have hSigned : ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2OneForm.RealForm) ∞
      (fun x : KnotHolonomy.Family.KnotComplement.Complement K × ↥Completion.PositiveTime =>
        temporalSignedRead σ (f x.1)) :=
    L.contDiff.contMDiff.comp (hf.comp contMDiff_fst)
  have hTime : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun x : KnotHolonomy.Family.KnotComplement.Complement K × ↥Completion.PositiveTime =>
        η x.2.val) :=
    hη.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)
  have hCoord (α : Fin 1 → Fin 4) :
      ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
        (fun x : KnotHolonomy.Family.KnotComplement.Complement K × ↥Completion.PositiveTime =>
          η x.2.val • temporalSignedRead σ (f x.1) (α 0)) := by
    apply (hTime.smul (((PiLp.proj (p := 2) (𝕜 := ℝ)
      (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2) (α 0)).contDiff.contMDiff).comp hSigned)).congr
    intro x
    rfl
  refine ⟨PiLp.contDiff_toLp.contMDiff.comp (contMDiff_pi_space.mpr hCoord),?_,?_⟩
  · exact (show IsCompact (tsupport f) from u.property).prod hJ
  · intro x hx
    apply PiLp.ext
    intro α
    change η x.2.val • temporalSignedRead σ (f x.1) (α 0) = 0
    by_cases hb : x.1 ∈ tsupport f
    · have ht : x.2 ∉ J := fun ht => hx ⟨hb,ht⟩
      rw [hZero x.2 ht,zero_smul]
    · have hfZero : f x.1 = 0 := image_eq_zero_of_notMem_tsupport hb
      rw [hfZero]
      have hSignedZero : temporalSignedRead σ (0 : SU2OneForm.RealForm) = 0 :=
        (temporalSignedLinear σ).map_zero
      rw [hSignedZero]
      simp

end Pro002V004.OriginalBoundaryCompactStripCoefficients

end -- noncomputable section for OriginalBoundaryCompactStripCoefficients

