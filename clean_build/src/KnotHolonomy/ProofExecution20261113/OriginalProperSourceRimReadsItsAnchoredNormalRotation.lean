import KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions

namespace KnotHolonomy.ProofExecution20261113.OriginalProperSourceRimReadsItsAnchoredNormalRotation

open private properSourceBoundaryCurve_contMDiff from KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open private normal_potential_reads_tangent from KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions

local notation "E" => Model 2
local notation "I" => 𝓡∂ 2
local notation "J" => 𝓡 2
local notation "R" => 𝓘(ℝ,ℝ)
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "φ" => Completion.surfaceCore
local notation "rim" => properSourceBoundaryCurve

section Actual
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold J ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "Σ" => Completion.Surface d

def rimRotation (a b : Σ) (side : Bool) (i j : Fin 2) (θ : ℝ) : ℝ :=
  CompletionOrientedNormalFrame.frameTransition d a b (φ d (rim d side θ)) i j

def rimDensity (a : Σ) (side : Bool) (θ : ℝ) : ℝ :=
  properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) side θ

def rimCommon (a b : Σ) (side : Bool) : Set ℝ :=
  (rim d side) ⁻¹' (goodCorePatch d a ∩ goodCorePatch d b)

def rimAnchorCos (a b : Σ) (side : Bool) (θ₀ θ : ℝ) : ℝ :=
  rimRotation d a b side 0 0 θ₀ * rimRotation d a b side 0 0 θ +
    rimRotation d a b side 1 0 θ₀ * rimRotation d a b side 1 0 θ

def rimAnchorSin (a b : Σ) (side : Bool) (θ₀ θ : ℝ) : ℝ :=
  rimRotation d a b side 0 0 θ₀ * rimRotation d a b side 1 0 θ -
    rimRotation d a b side 1 0 θ₀ * rimRotation d a b side 0 0 θ

def rimAnchorAngle (a b : Σ) (side : Bool) (θ₀ θ : ℝ) : ℝ :=
  Real.arctan (rimAnchorSin d a b side θ₀ θ / rimAnchorCos d a b side θ₀ θ)

private theorem rimPhysical_smooth (side : Bool) :
    ContMDiff R J ∞ (φ d ∘ rim d side) :=
  (G₀ d).surfaceCore_smooth.comp (properSourceBoundaryCurve_contMDiff d side)

private theorem rimNormal_overlap (a b : Σ) (side : Bool) {θ : ℝ}
    (h : θ ∈ rimCommon d a b side) :
    φ d (rim d side θ) ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a ∩
      CompletionNormalQuotientLocalFactory.localBaseSet d b := by
  rw [← (CompletionOrientedNormalFrame.surfaceChart_spec d a).1,
      ← (CompletionOrientedNormalFrame.surfaceChart_spec d b).1]
  exact h

theorem rimCommon_isOpen (a b : Σ) (side : Bool) : IsOpen (rimCommon d a b side) := by
  have h (q : Σ) : IsOpen (goodCorePatch d q) :=
    (CompletionOrientedNormalFrame.surfaceChart d q).open_target.preimage
      (G₀ d).surfaceCore_smooth.continuous
  exact ((h a).inter (h b)).preimage (properSourceBoundaryCurve_contMDiff d side).continuous

theorem rimRotation_spec (a b : Σ) (side : Bool) {θ : ℝ}
    (h : θ ∈ rimCommon d a b side) :
    let M := CompletionOrientedNormalFrame.frameTransition d a b (φ d (rim d side θ))
    M.det = 1 ∧ (∀ j : Fin 2,
      CompletionOrientedNormalFrame.orientedNormalFrame d b j (φ d (rim d side θ)) =
        ∑ i : Fin 2, M i j •
          CompletionOrientedNormalFrame.orientedNormalFrame d a i (φ d (rim d side θ))) ∧
    (rimRotation d a b side 0 0 θ)^2 + (rimRotation d a b side 1 0 θ)^2 = 1 := by
  have H := (CompletionOrientedNormalFrame.frameTransition_spec d a b).2 _
    (rimNormal_overlap d a b side h)
  exact ⟨H.2.1, H.2.2.1, H.2.2.2.2⟩

private theorem rimRotation_smoothAt (a b : Σ) (side : Bool) {θ : ℝ}
    (h : θ ∈ rimCommon d a b side) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (rimRotation d a b side i j) θ := by
  have hO := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d b)
  have H := ((CompletionOrientedNormalFrame.frameTransition_spec d a b).1 i j).contMDiffAt
    (hO.mem_nhds (rimNormal_overlap d a b side h))
  exact (H.comp θ (rimPhysical_smooth d side θ)).contDiffAt

private theorem rimPhysical_velocity (side : Bool) (θ : ℝ) :
    mfderiv R J (φ d ∘ rim d side) θ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1) =
      mfderiv I J (φ d) (rim d side θ) (properSourceBoundaryVelocity d side θ) := by
  exact mfderiv_comp_apply θ
    (((G₀ d).surfaceCore_smooth (rim d side θ)).mdifferentiableAt (by simp))
    ((properSourceBoundaryCurve_contMDiff d side θ).mdifferentiableAt (by simp)) _

private theorem rimRotation_derivative (a b : Σ) (side : Bool) {θ : ℝ}
    (h : θ ∈ rimCommon d a b side) (i j : Fin 2) :
    fderiv ℝ (rimRotation d a b side i j) θ 1 =
      mvfderiv J (fun q => CompletionOrientedNormalFrame.frameTransition d a b q i j)
        (φ d (rim d side θ)) (mfderiv I J (φ d) (rim d side θ)
          (properSourceBoundaryVelocity d side θ)) := by
  let γ := φ d ∘ rim d side
  have hO := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d b)
  have hr := ((CompletionOrientedNormalFrame.frameTransition_spec d a b).1 i j).contMDiffAt
    (hO.mem_nhds (rimNormal_overlap d a b side h))
  have H := mvfderiv_comp_apply θ (hr.mdifferentiableAt (by simp))
    ((rimPhysical_smooth d side θ).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)
  rw [mvfderiv_eq_fderiv] at H
  change fderiv ℝ (rimRotation d a b side i j) θ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)) =
      mvfderiv J (fun q => CompletionOrientedNormalFrame.frameTransition d a b q i j) (γ θ)
        (mfderiv R J γ θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)) at H
  rw [ContinuousLinearEquiv.apply_symm_apply, rimPhysical_velocity] at H
  exact H

private theorem rimDensity_diff (a b : Σ) (side : Bool) {θ : ℝ}
    (h : θ ∈ rimCommon d a b side) :
    rimDensity d b side θ - rimDensity d a side θ =
      rimRotation d a b side 0 0 θ * fderiv ℝ (rimRotation d a b side 1 0) θ 1 -
      rimRotation d a b side 1 0 θ * fderiv ℝ (rimRotation d a b side 0 0) θ 1 := by
  let p := rim d side θ
  let v := properSourceBoundaryVelocity d side θ
  let V := mfderiv I J (φ d) p v
  have ha : p ∈ goodCorePatch d a := h.1
  have hb : p ∈ goodCorePatch d b := h.2
  have A := normal_potential_reads_tangent d a p ha v
  have B := normal_potential_reads_tangent d b p hb v
  have H := CompletionScalarNormalReadout.scalarConnection_overlap d a b (φ d p)
    (rimNormal_overlap d a b side h) V
  dsimp only at H
  rw [← rimRotation_derivative d a b side h 0 0, ← rimRotation_derivative d a b side h 1 0] at H
  change physicalChartCorePotential d b p v - physicalChartCorePotential d a p v = _
  rw [A, B]
  change CompletionScalarNormalReadout.scalarConnection d b (φ d p) V -
    CompletionScalarNormalReadout.scalarConnection d a (φ d p) V = _
  change CompletionScalarNormalReadout.scalarConnection d b (φ d p) V =
    CompletionScalarNormalReadout.scalarConnection d a (φ d p) V +
      rimRotation d a b side 0 0 θ * fderiv ℝ (rimRotation d a b side 1 0) θ 1 -
      rimRotation d a b side 1 0 θ * fderiv ℝ (rimRotation d a b side 0 0) θ 1 at H
  linarith only [H]

private theorem anchor_unit (c r C S : ℝ) (h₀ : C ^ 2 + S^2 = 1) (h : c^2+r^2=1) :
    (C*c+S*r)^2 + (C*r-S*c)^2 = 1 := by
  calc
    _ = (C ^ 2+S^2)*(c^2+r^2) := by ring
    _ = 1 := by rw [h₀,h,one_mul]

private theorem anchor_denominator (C S : ℝ) (hp : 0 < C) (hu : C ^ 2 + S^2 = 1) :
    1 + (S/C)^2 = 1/C ^ 2 := by
  have hC := ne_of_gt hp
  calc
    _ = (C ^ 2 + S^2)/C ^ 2 := by field_simp [hC]
    _ = _ := by rw [hu]

private theorem anchor_argument_hasDerivAt {c r : ℝ → ℝ} {θ dc dr : ℝ}
    (hc : HasDerivAt c dc θ) (hr : HasDerivAt r dr θ) (C₀ S₀ : ℝ)
    (h₀ : C₀^2+S₀^2=1) (h : (c θ)^2+(r θ)^2=1)
    (hp : 0 < C₀*c θ+S₀*r θ) :
    HasDerivAt (fun t => Real.arctan ((C₀*r t-S₀*c t)/(C₀*c t+S₀*r t)))
      (c θ*dr-r θ*dc) θ := by
  let C := C₀*c θ+S₀*r θ
  let S := C₀*r θ-S₀*c θ
  have hC : C ≠ 0 := ne_of_gt hp
  have hdC := (hc.const_mul C₀).add (hr.const_mul S₀)
  have hdS := (hr.const_mul C₀).sub (hc.const_mul S₀)
  have hDiv := hdS.div hdC hC
  have hRaw := (Real.hasDerivAt_arctan' (S/C)).comp θ hDiv
  have hdet :
      (C₀*dr-S₀*dc)*C - S*(C₀*dc+S₀*dr) = c θ*dr-r θ*dc := by
    calc
      _ = (C₀^2+S₀^2)*(c θ*dr-r θ*dc) := by dsimp only [C,S]; ring
      _ = _ := by rw [h₀,one_mul]
  have he :
      (1+(S/C)^2)⁻¹ * (((C₀*dr-S₀*dc)*C-S*(C₀*dc+S₀*dr))/C ^ 2) = c θ*dr-r θ*dc := by
    rw [anchor_denominator C S hp (anchor_unit _ _ _ _ h₀ h), hdet, one_div, inv_inv]
    field_simp [hC]
  change HasDerivAt _ ((1+(S/C)^2)⁻¹ *
    (((C₀*dr-S₀*dc)*C-S*(C₀*dc+S₀*dr))/C ^ 2)) θ at hRaw
  rw [he] at hRaw
  exact hRaw

theorem actual_rim_angle_at (a b : Σ) (side : Bool) {θ₀ θ : ℝ}
    (h₀ : θ₀ ∈ rimCommon d a b side) (h : θ ∈ rimCommon d a b side)
    (hp : 0 < rimAnchorCos d a b side θ₀ θ) :
    HasDerivAt (rimAnchorAngle d a b side θ₀)
      (rimDensity d b side θ - rimDensity d a side θ) θ ∧
    Real.cos (rimAnchorAngle d a b side θ₀ θ) = rimAnchorCos d a b side θ₀ θ ∧
    Real.sin (rimAnchorAngle d a b side θ₀ θ) = rimAnchorSin d a b side θ₀ θ := by
  let c := rimRotation d a b side 0 0
  let r := rimRotation d a b side 1 0
  have hc := ((rimRotation_smoothAt d a b side h 0 0).differentiableAt (by simp)).hasFDerivAt
  have hr := ((rimRotation_smoothAt d a b side h 1 0).differentiableAt (by simp)).hasFDerivAt
  have U₀ := (rimRotation_spec d a b side h₀).2.2
  have U := (rimRotation_spec d a b side h).2.2
  have H := anchor_argument_hasDerivAt hc.hasDerivAt hr.hasDerivAt (c θ₀) (r θ₀) U₀ U hp
  let C := rimAnchorCos d a b side θ₀ θ
  let S := rimAnchorSin d a b side θ₀ θ
  have hu : C ^ 2+S^2=1 := anchor_unit (c θ) (r θ) (c θ₀) (r θ₀) U₀ U
  have hposC : 0 < C := hp
  have hAbs : |C| = C := abs_of_pos hposC
  have den := anchor_denominator C S hposC hu
  refine ⟨?_, ?_, ?_⟩
  · rw [rimDensity_diff d a b side h]
    exact H
  · change Real.cos (Real.arctan (S/C)) = C
    rw [Real.cos_arctan, den]
    simpa only [one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs, inv_inv] using hAbs
  · change Real.sin (Real.arctan (S/C)) = S
    rw [Real.sin_arctan, den]
    simpa only [one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs, div_inv_eq_mul, hAbs] using
      (div_mul_cancel₀ S (ne_of_gt hposC))

theorem rim_density_difference_continuousOn (a b : Σ) (side : Bool) :
    ContinuousOn (fun θ => rimDensity d b side θ - rimDensity d a side θ)
      (rimCommon d a b side) := by
  have hcont (i : Fin 2) (θ : ℝ) (hθ : θ ∈ rimCommon d a b side) :=
    (rimRotation_smoothAt d a b side hθ i 0).continuousAt
  have hD (i : Fin 2) (θ : ℝ) (hθ : θ ∈ rimCommon d a b side) :
      ContinuousAt (fun t => fderiv ℝ (rimRotation d a b side i 0) t 1) θ :=
    ((rimRotation_smoothAt d a b side hθ i 0).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const
  have H : ContinuousOn
      (fun θ => rimRotation d a b side 0 0 θ * fderiv ℝ (rimRotation d a b side 1 0) θ 1 -
        rimRotation d a b side 1 0 θ * fderiv ℝ (rimRotation d a b side 0 0) θ 1)
      (rimCommon d a b side) := by
    intro θ hθ
    exact (((hcont 0 θ hθ).mul (hD 1 θ hθ)).sub
      ((hcont 1 θ hθ).mul (hD 0 θ hθ))).continuousWithinAt
  exact H.congr (fun _ hθ => rimDensity_diff d a b side hθ)

theorem actual_rim_angle_open_neighborhood (a b : Σ) (side : Bool) {θ₀ : ℝ}
    (h₀ : θ₀ ∈ rimCommon d a b side) :
    rimAnchorCos d a b side θ₀ θ₀ = 1 ∧ rimAnchorAngle d a b side θ₀ θ₀ = 0 ∧
    ∀ᶠ θ in 𝓝 θ₀, θ ∈ rimCommon d a b side ∧ 0 < rimAnchorCos d a b side θ₀ θ := by
  have U := (rimRotation_spec d a b side h₀).2.2
  have hC : rimAnchorCos d a b side θ₀ θ₀ = 1 := by simpa only [rimAnchorCos, pow_two] using U
  have hS : rimAnchorSin d a b side θ₀ θ₀ = 0 := by
    simp only [rimAnchorSin]
    ring
  have hCc : ContinuousAt (rimAnchorCos d a b side θ₀) θ₀ :=
    (continuousAt_const.mul (rimRotation_smoothAt d a b side h₀ 0 0).continuousAt).add
      (continuousAt_const.mul (rimRotation_smoothAt d a b side h₀ 1 0).continuousAt)
  have he : ∀ᶠ θ in 𝓝 θ₀, 0 < rimAnchorCos d a b side θ₀ θ :=
    hCc.eventually (lt_mem_nhds (by rw [hC]; exact zero_lt_one))
  have hU : ∀ᶠ θ in 𝓝 θ₀, θ ∈ rimCommon d a b side :=
    (rimCommon_isOpen d a b side).mem_nhds h₀
  exact ⟨hC, by simp [rimAnchorAngle,hS], hU.and he⟩

theorem the_original_proper_source_rim_reads_its_anchored_angle (a b : Σ) (side : Bool)
    {θ₀ : ℝ} (h₀ : θ₀ ∈ rimCommon d a b side) :
    rimAnchorCos d a b side θ₀ θ₀ = 1 ∧ rimAnchorAngle d a b side θ₀ θ₀ = 0 ∧
    (∀ᶠ θ in 𝓝 θ₀, θ ∈ rimCommon d a b side ∧ 0 < rimAnchorCos d a b side θ₀ θ) ∧
    ∀ x y : ℝ, (∀ θ ∈ uIcc x y, θ ∈ rimCommon d a b side ∧ 0 < rimAnchorCos d a b side θ₀ θ) →
      IntervalIntegrable (fun θ => rimDensity d b side θ - rimDensity d a side θ) volume x y ∧
      (∫ θ in x..y, rimDensity d b side θ - rimDensity d a side θ) =
        rimAnchorAngle d a b side θ₀ y - rimAnchorAngle d a b side θ₀ x := by
  obtain ⟨hC,hA,hU⟩ := actual_rim_angle_open_neighborhood d a b side h₀
  refine ⟨hC,hA,hU,?_⟩
  intro x y hxy
  have hi : IntervalIntegrable (fun θ => rimDensity d b side θ - rimDensity d a side θ) volume x y :=
    ((rim_density_difference_continuousOn d a b side).mono
      (fun θ hθ => (hxy θ hθ).1)).intervalIntegrable
  refine ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi⟩
  exact fun θ hθ => (actual_rim_angle_at d a b side h₀ (hxy θ hθ).1 (hxy θ hθ).2).1

end Actual

theorem the_original_proper_source_rim_has_its_actual_relative_chart_angle :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a b : Completion.Surface d) (side : Bool) (θ₀ : ℝ),
    let p := properSourceBoundaryCurve d side
    let c := fun θ => CompletionOrientedNormalFrame.frameTransition d a b (Completion.surfaceCore d (p θ)) 0 0
    let r := fun θ => CompletionOrientedNormalFrame.frameTransition d a b (Completion.surfaceCore d (p θ)) 1 0
    let Ω := p ⁻¹' (goodCorePatch d a ∩ goodCorePatch d b)
    let C := fun θ => c θ₀ * c θ + r θ₀ * r θ
    let S := fun θ => c θ₀ * r θ - r θ₀ * c θ
    let A := fun θ => Real.arctan (S θ / C θ)
    let D := fun θ =>
      properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d b) side θ -
      properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) side θ
    θ₀ ∈ Ω →
    C θ₀ = 1 ∧ A θ₀ = 0 ∧ (∀ᶠ θ in 𝓝 θ₀, θ ∈ Ω ∧ 0 < C θ) ∧
    (∀ θ, θ ∈ Ω → 0 < C θ →
      let M := CompletionOrientedNormalFrame.frameTransition d a b (Completion.surfaceCore d (p θ))
      M.det = 1 ∧ (∀ j : Fin 2,
        CompletionOrientedNormalFrame.orientedNormalFrame d b j (Completion.surfaceCore d (p θ)) =
          ∑ i : Fin 2, M i j •
            CompletionOrientedNormalFrame.orientedNormalFrame d a i (Completion.surfaceCore d (p θ))) ∧
      HasDerivAt A (D θ) θ ∧ Real.cos (A θ) = C θ ∧ Real.sin (A θ) = S θ) ∧
    ∀ x y : ℝ, (∀ θ ∈ uIcc x y, θ ∈ Ω ∧ 0 < C θ) →
      IntervalIntegrable D volume x y ∧ (∫ θ in x..y, D θ) = A y - A x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro a b side θ₀ h₀
  obtain ⟨hC,hA,hU,hInt⟩ := the_original_proper_source_rim_reads_its_anchored_angle d a b side h₀
  refine ⟨hC,hA,hU,?_,hInt⟩
  intro θ hθ hp
  obtain ⟨hd,hf,_⟩ := rimRotation_spec d a b side hθ
  exact ⟨hd,hf,actual_rim_angle_at d a b side h₀ hθ hp⟩

end KnotHolonomy.ProofExecution20261113.OriginalProperSourceRimReadsItsAnchoredNormalRotation
