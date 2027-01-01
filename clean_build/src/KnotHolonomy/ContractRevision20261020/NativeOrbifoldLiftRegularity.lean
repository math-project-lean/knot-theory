import KnotHolonomy.ContractRevision20261020.NativeOrbifoldFrameAlgebra
import KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.NativeOriginalSectionCalculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Every smooth original adjoint section has a smooth literal lift off
the axis. This is proved from the actual chart's smooth evaluation of
original rank-two sections and its exact conjugation law. No separate
smoothness hypothesis on the fiber isometry is introduced. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldLiftRegularity
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeOrbifoldFrameAlgebra NativeCurvatureUniqueness NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)

/-- Smoothness of the same chart isometry on the same original section,
proved locally by a genuine smooth frame spanning at the chosen point. -/
theorem actualOrbifoldLift_contMDiff (T : Section E) (hT : SmoothSection E J T) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let O : TopologicalSpace.Opens (Model 4) :=
      ⟨OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
    ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,AdjointModel) ∞
      (fun z : O => C.fiberIsometry z (T (coverPoint ν C.chart z))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let O : TopologicalSpace.Opens (Model 4) :=
    ⟨OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
  change ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,AdjointModel) ∞
    (fun z : O => C.fiberIsometry z (T (coverPoint ν C.chart z)))
  intro z₀
  choose s hs hsz using fun j : Fin 2 => smoothOriginalSection_value_exists E
    (coverPoint ν C.chart z₀) ((C.unitaryFrame z₀).symm (standardModelBasis j))
  let U : O → EndModel := fun z => matrixFromColumns
    (fun j => C.unitaryFrame z (s j (coverPoint ν C.chart z)))
  let V : O → EndModel := fun z => matrixFromColumns
    (fun j => C.unitaryFrame z (AdjointFiber.toEnd _ (T (coverPoint ν C.chart z))
      (s j (coverPoint ν C.chart z))))
  have hU : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,EndModel) ∞ U := by
    exact (matrixFromColumns.restrictScalars ℝ).contDiff.comp_contMDiff
      (contMDiff_pi_space.mpr (fun j => C.frame_evaluation_smooth (s j) (hs j)))
  have hV : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,EndModel) ∞ V := by
    exact (matrixFromColumns.restrictScalars ℝ).contDiff.comp_contMDiff
      (contMDiff_pi_space.mpr (fun j => C.frame_evaluation_smooth
        (fun q => AdjointFiber.toEnd _ (T q) (s j q))
        (originalAdjointEnd_section_smooth E J T hT (s j) (hs j))))
  have hU₀ : U z₀ = 1 := by
    have hcols : (fun j => C.unitaryFrame z₀ (s j (coverPoint ν C.chart z₀))) =
        standardModelBasis := by
      funext j
      rw [hsz j]
      exact (C.unitaryFrame z₀).apply_symm_apply _
    change matrixFromColumns _ = 1
    rw [hcols, matrixFromColumns_basis]
  have hUV (z : O) :
      AdjointFiber.toEnd SU2Model (C.fiberIsometry z (T (coverPoint ν C.chart z))) *
        U z = V z := by
    change AdjointFiber.toEnd SU2Model _ * matrixFromColumns _ = matrixFromColumns _
    rw [matrixFromColumns_mul]
    apply congrArg matrixFromColumns
    funext j
    rw [C.frame_conjugation]
    change C.unitaryFrame z (AdjointFiber.toEnd _ (T (coverPoint ν C.chart z))
      ((C.unitaryFrame z).symm (C.unitaryFrame z (s j (coverPoint ν C.chart z))))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hInv₀ : ContDiffAt ℝ ∞ (Ring.inverse : EndModel → EndModel) (U z₀) := by
    rw [hU₀]
    exact contDiffAt_ringInverse ℝ (1 : EndModelˣ)
  have hInv : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,EndModel) ∞
      (fun z : O => Ring.inverse (U z)) z₀ :=
    hInv₀.comp_contMDiffAt (hU z₀)
  have hunit : ∀ᶠ z : O in 𝓝 z₀, IsUnit (U z) := by
    have h₀ : IsUnit (U z₀) := by rw [hU₀]; exact isUnit_one
    exact hU.continuous.continuousAt.eventually (Units.isOpen.mem_nhds h₀)
  have hprod : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,EndModel) ∞
      (fun z : O => V z * Ring.inverse (U z)) z₀ :=
    (contDiff_mul : ContDiff ℝ ∞ (fun p : EndModel × EndModel => p.1 * p.2)).comp_contMDiffAt
      ((hV z₀).prodMk_space hInv)
  have hrec := modelEndRetraction.contDiff.comp_contMDiffAt hprod
  apply hrec.congr_of_eventuallyEq
  filter_upwards [hunit] with z hz
  exact (modelEndRetraction_mul_inverse
    (C.fiberIsometry z (T (coverPoint ν C.chart z))) (U z) (V z) (hUV z) hz).symm

/-- Smoothness of the literal original `localLift` on its genuine open
off-axis source, including the exact default-value definition outside. -/
theorem localLift_contDiffOn (T : Section E) (hT : SmoothSection E J T) :
    ContDiffOn ℝ ∞ (localLift E C T) (OffAxisSource (G := G) ν C.chart) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let O : TopologicalSpace.Opens (Model 4) :=
    ⟨OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
  have hf := actualOrbifoldLift_contMDiff E J C T hT
  intro z hz
  have hsub : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,AdjointModel) ∞
      (fun w : O => localLift E C T w.val) (⟨z,hz⟩ : O) := by
    apply (hf (⟨z,hz⟩ : O)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun w => by simp [localLift, w.property])
  exact (contMDiffAt_subtype_iff.mp hsub).contDiffAt.contDiffWithinAt

#print axioms actualOrbifoldLift_contMDiff
#print axioms localLift_contDiffOn

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldLiftRegularity
