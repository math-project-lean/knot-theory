import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarLogPolar
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverPhase

/-! Genuine smooth local lifts of the actual log-polar collar parametrization.
The already sealed normalPhase map is reused, with its native Circle-valued
smoothness derived on the punctured normal plane. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

local instance collarComplex_finrank : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  Complex.finrank_real_complex_fact

/-- The true open normal domain on which the existing phase is smooth. -/
def normalPuncturedOpen : TopologicalSpace.Opens E2 :=
  ⟨{z | z ≠ 0}, isOpen_ne_fun continuous_id continuous_const⟩

/-- The existing unit-phase map is genuinely smooth into the native circle
manifold on the actual punctured plane. -/
theorem normalPhase_punctured_contMDiff :
    ContMDiff 𝓘(ℝ, E2) (𝓡 1) ∞ (fun z : normalPuncturedOpen => normalPhase z.val) := by
  have hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞
      (fun z : normalPuncturedOpen => normalComplexCLM (radialUnit z.val)) := by
    intro z
    apply (contMDiffAt_subtype_iff (U := normalPuncturedOpen)
      (f := fun y : E2 => normalComplexCLM (radialUnit y))).mpr
    exact (normalComplexCLM.contDiff.contDiffAt.comp z.val (radialUnit_contDiffAt z.property)).contMDiffAt
  have hs := hc.codRestrict_sphere (n := 1) (fun z : normalPuncturedOpen => by
    rw [← normalPhase_coe z.property]
    exact (normalPhase z.val).property)
  convert! hs using 1
  funext z
  apply Subtype.ext
  exact normalPhase_coe z.property

/-- The actual phase has the claimed native germ at each nonzero normal point. -/
theorem normalPhase_contMDiffAt {z : E2} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E2) (𝓡 1) ∞ normalPhase z :=
  (contMDiffAt_subtype_iff (U := normalPuncturedOpen) (f := normalPhase)).mp
    (normalPhase_punctured_contMDiff ⟨z, hz⟩)

/-- Radius and the existing full unit phase reconstruct the actual oriented
normal vector, on precisely the punctured domain. -/
theorem normalPhase_reconstruct {z : E2} (hz : z ≠ 0) :
    ‖z‖ • circleCoordinates (normalPhase z) = z := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change normalComplexCLM (‖z‖ • circleCoordinates (normalPhase z)) = normalComplexCLM z
  rw [map_smul, normalComplexCLM_circle, normalPhase_coe hz]
  change ‖z‖ • normalComplexCLM (‖z‖⁻¹ • z) = normalComplexCLM z
  rw [map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

/-- Actual local angle lifts, centered at a chosen genuine cover point. -/
def collarLogLocalLift (w : CollarLogCoordinates) (x : Source) : CollarLogCoordinates :=
  (circleLocalLift w.1 x.1,
    (Real.log ‖x.2‖, circleLocalLift w.2.2 (normalPhase x.2)))

/-- The local lift is a genuine right inverse at every nonzero source point;
only its smoothness, not this equality, is local. -/
theorem collarLogLocalLift_projects (w : CollarLogCoordinates) (x : Source) (hx : x.2 ≠ 0) :
    collarLogPolar (collarLogLocalLift w x) = x := by
  apply Prod.ext
  · exact circleLocalLift_projects w.1 x.1
  · change Real.exp (Real.log ‖x.2‖) •
      circleCoordinates (Circle.exp (circleLocalLift w.2.2 (normalPhase x.2))) = x.2
    rw [Real.exp_log (norm_pos_iff.mpr hx), circleLocalLift_projects]
    exact normalPhase_reconstruct hx

@[simp] theorem collarLogLocalLift_center (w : CollarLogCoordinates) :
    collarLogLocalLift w (collarLogPolar w) = w := by
  apply Prod.ext
  · exact circleLocalLift_center w.1
  · apply Prod.ext
    · change Real.log ‖(collarLogPolar w).2‖ = w.2.1
      rw [collarLogPolar_normal_norm, Real.log_exp]
    · change circleLocalLift w.2.2 (normalPhase (polarPoint (Real.exp w.2.1, w.2.2))) = w.2.2
      rw [normalPhase_polar (Real.exp_pos _), circleLocalLift_center]

/-- These true local lifts are smooth in the existing source manifold near
the chosen cover point, including points on a principal-argument cut ray. -/
theorem collarLogLocalLift_contMDiffAt (w : CollarLogCoordinates) :
    ContMDiffAt sourceModel 𝓘(ℝ, CollarLogCoordinates) ∞
      (collarLogLocalLift w) (collarLogPolar w) := by
  have hz := collarLogPolar_normal_ne_zero w
  have hl : ContMDiffAt sourceModel 𝓘(ℝ, ℝ) ∞
      (fun x : Source => circleLocalLift w.1 x.1) (collarLogPolar w) :=
    (circleLocalLift_contMDiffAt w.1).comp (f := fun x : Source => x.1) (collarLogPolar w) contMDiffAt_fst
  have hlog : ContDiffAt ℝ ∞ (fun z : E2 => Real.log ‖z‖) (collarLogPolar w).2 :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hz)).comp _ (contDiffAt_norm ℝ hz)
  have hr : ContMDiffAt sourceModel 𝓘(ℝ, ℝ) ∞
      (fun x : Source => Real.log ‖x.2‖) (collarLogPolar w) :=
    hlog.contMDiffAt.comp (f := fun x : Source => x.2) (collarLogPolar w) contMDiffAt_snd
  have hp : ContMDiffAt sourceModel (𝓡 1) ∞
      (fun x : Source => normalPhase x.2) (collarLogPolar w) :=
    (normalPhase_contMDiffAt hz).comp (f := fun x : Source => x.2) (collarLogPolar w) contMDiffAt_snd
  have hθ : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleLocalLift w.2.2)
      (normalPhase (collarLogPolar w).2) := by
    change ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleLocalLift w.2.2)
      (normalPhase (polarPoint (Real.exp w.2.1, w.2.2)))
    rw [normalPhase_polar (Real.exp_pos _)]
    exact circleLocalLift_contMDiffAt w.2.2
  exact hl.prodMk_space (hr.prodMk_space (hθ.comp (f := fun x : Source => normalPhase x.2) (collarLogPolar w) hp))

end KnotHolonomy.Dots.Development.FlatCorrespondence
