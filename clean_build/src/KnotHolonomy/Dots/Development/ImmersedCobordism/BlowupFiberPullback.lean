import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSquareIntegral

/-! # Genuine fiber maps and their actual differential-form pullbacks -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem complexTwoForm_ext_frame (A B : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (h : A ![1,Complex.I] = B ![1,Complex.I]) : A = B := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [A.toAlternatingMap.eq_smul_basis_det Complex.basisOneI,
    B.toAlternatingMap.eq_smul_basis_det Complex.basisOneI]
  congr 1
  change A (Complex.basisOneI : Fin 2 → ℂ) = B (Complex.basisOneI : Fin 2 → ℂ)
  rw [Complex.coe_basisOneI]
  exact h

def blowupFiberAffine (z : ℂ) (u : ℂ) : ℂ × ℂ := (z,u)

theorem blowupFiberAffine_hasFDerivAt (z u : ℂ) :
    HasFDerivAt (blowupFiberAffine z) (ContinuousLinearMap.inr ℝ ℂ ℂ) u := by
  have h := (hasFDerivAt_const (x := u) z).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)
  exact h

def blowupFiberParameter (b : Bool) (z : ℂ) : ℂ → LocalBlowup :=
  (compactFormLocalChart b).symm ∘ blowupFiberAffine z

theorem blowupFiberParameter_smooth (b : Bool) (z : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (blowupFiberParameter b z) :=
  (compactFormLocalChart_inverse_smooth b).comp (contDiff_const.prodMk contDiff_id).contMDiff

def localBlowupCurveTangent (φ : ℂ → LocalBlowup) (u : ℂ) : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ) (φ u) :=
  (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) φ u).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.toContinuousLinearMap

def localBlowupTwoFormCurvePullback (α : LocalBlowupTwoForm) (φ : ℂ → LocalBlowup) (u : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  (α (φ u)).compContinuousLinearMap (localBlowupCurveTangent φ u)

theorem blowupFiberParameter_tangent (b : Bool) (z u h : ℂ) :
    localBlowupCurveTangent (blowupFiberParameter b z) u h =
      localBlowupChartTangent (compactFormLocalChart b).symm (z,u) (0,h) := by
  have hφ := ((compactFormLocalChart_inverse_smooth b) (z,u)).mdifferentiableAt (by simp)
  have hi := (blowupFiberAffine_hasFDerivAt z u).differentiableAt.mdifferentiableAt
  have hc := mfderiv_comp u hφ hi
  rw [mfderiv_eq_fderiv] at hc
  have hf : fderiv ℝ (Prod.mk z : ℂ → ℂ × ℂ) u = ContinuousLinearMap.inr ℝ ℂ ℂ :=
    (blowupFiberAffine_hasFDerivAt z u).fderiv
  rw [hf] at hc
  have he := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm h)) hc
  change localBlowupCurveTangent (blowupFiberParameter b z) u h =
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (compactFormLocalChart b).symm (z,u))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (z,u)).symm
        (0,(NormedSpace.fromTangentSpace (𝕜 := ℝ) u) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm h))) at he
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  exact he

theorem localBlowupTwoFormCurvePullback_fiber (α : LocalBlowupTwoForm) (b : Bool) (z u : ℂ) :
    localBlowupTwoFormCurvePullback α (blowupFiberParameter b z) u =
      (localBlowupTwoFormChart α (compactFormLocalChart b).symm (z,u)).compContinuousLinearMap
        (ContinuousLinearMap.inr ℝ ℂ ℂ) := by
  apply ContinuousAlternatingMap.ext
  intro t
  change α ((compactFormLocalChart b).symm (z,u))
    (fun i => localBlowupCurveTangent (blowupFiberParameter b z) u (t i)) =
    α ((compactFormLocalChart b).symm (z,u))
      (fun i => localBlowupChartTangent (compactFormLocalChart b).symm (z,u) (0,t i))
  congr 1
  funext i
  exact blowupFiberParameter_tangent b z u (t i)

end KnotHolonomy.Dots.Development.ImmersedCobordism
