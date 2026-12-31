import KnotHolonomy.Family.KnotExteriorCollar
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual smooth inverse polar coordinates for the exterior collar

The angle is the literal normalized nonzero normal vector, and the signed
collar time is its norm minus the frozen tube radius. Actual tube inverses
are smooth by the proved actual local diffeomorphisms.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Family.KnotExteriorPolarCoordinates
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.Family.KnotExteriorCollar

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- The actual punctured real normal plane. -/
def nonzeroPlaneOpen : TopologicalSpace.Opens E2 :=
  ⟨{v | v ≠ 0}, isOpen_compl_singleton⟩
abbrev NonzeroPlane := nonzeroPlaneOpen

/-- The literal normalized actual normal angle. -/
def polarAngle (v : NonzeroPlane) : Circle :=
  ⟨Complex.orthonormalBasisOneI.repr.symm (‖(v : E2)‖⁻¹ • (v : E2)), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.orthonormalBasisOneI.repr.symm.norm_map]
    simp [norm_smul, (norm_pos_iff.mpr v.2).ne']⟩

theorem normalNorm_contMDiff :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun v : NonzeroPlane => ‖(v : E2)‖) := by
  intro v
  exact ((contDiffAt_norm ℝ v.2).contMDiffAt).comp v (contMDiff_subtype_val v)

theorem polarAngle_contMDiff : ContMDiff 𝓘(ℝ, E2) (𝓡 1) ∞ polarAngle := by
  have hn : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun v : NonzeroPlane => ‖(v : E2)‖⁻¹ • (v : E2)) :=
    (normalNorm_contMDiff.inv₀ (fun v => (norm_pos_iff.mpr v.2).ne')).smul contMDiff_subtype_val
  have hc := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hn
  exact hc.codRestrict_sphere _

@[simp] theorem circleCoordinates_polarAngle (v : NonzeroPlane) :
    circleCoordinates (polarAngle v) = ‖(v : E2)‖⁻¹ • (v : E2) :=
  Complex.orthonormalBasisOneI.repr.apply_symm_apply _

/-- The actual punctured source, with its actual open-submanifold topology. -/
def puncturedSourceOpen : TopologicalSpace.Opens Source :=
  ⟨{p | p.2 ≠ 0}, isOpen_compl_singleton.preimage continuous_snd⟩
abbrev PuncturedSource := puncturedSourceOpen

def normalPart (p : PuncturedSource) : NonzeroPlane := ⟨(p : Source).2, p.2⟩

theorem normalPart_contMDiff : ContMDiff sourceModel 𝓘(ℝ, E2) ∞ normalPart := by
  apply (ContMDiff.subtypeVal_comp_iff nonzeroPlaneOpen normalPart).mp
  exact contMDiff_snd.comp contMDiff_subtype_val

/-- The literal actual smooth inverse polar coordinates, including signed real time. -/
def polarInverse (K : Representative) (p : PuncturedSource) : TorusSource × ℝ :=
  (((p : Source).1, polarAngle (normalPart p)), ‖(p : Source).2‖ - tubeRadius K)

theorem polarInverse_contMDiff (K : Representative) :
    ContMDiff sourceModel collarModel ∞ (polarInverse K) :=
  ((contMDiff_fst.comp contMDiff_subtype_val).prodMk
    (polarAngle_contMDiff.comp normalPart_contMDiff)).prodMk
      ((normalNorm_contMDiff.comp normalPart_contMDiff).sub contMDiff_const)

/-- A total function for chart extensions; only its actual punctured-source restriction is used. -/
def polarInverseTotal (K : Representative) (p : Source) : TorusSource × ℝ := by
  classical
  exact if h : p.2 ≠ 0 then polarInverse K ⟨p, h⟩ else ((p.1, 1), -tubeRadius K)

theorem polarInverseTotal_contMDiffAt (K : Representative) (p : Source) (hp : p.2 ≠ 0) :
    ContMDiffAt sourceModel collarModel ∞ (polarInverseTotal K) p := by
  have he : (fun q : PuncturedSource => polarInverseTotal K (q : Source)) = polarInverse K := by
    funext q
    simp [polarInverseTotal, show (q : Source).2 ≠ 0 from q.2]
  have hc : ContMDiffAt sourceModel collarModel ∞
      (fun q : PuncturedSource => polarInverseTotal K (q : Source)) ⟨p, hp⟩ := by
    rw [he]
    exact polarInverse_contMDiff K _
  exact contMDiffAt_subtype_iff.mp hc

/-- Actual smoothness of the existing larger tube inverse, from its actual local inverses. -/
theorem extendedTubularHomeomorph_contMDiffOn_symm (K : Representative) :
    ContMDiffOn (𝓡 3) sourceModel ∞ (extendedTubularHomeomorph K).symm
      (extendedTubularHomeomorph K).target := by
  intro y hy
  let H := extendedTubularHomeomorph K
  have hx : H.symm y ∈ (extendedDomainOpen K : Set Source) := H.map_target hy
  let h := tubeMap_isLocalDiffeomorphOn_extended K ⟨H.symm y, hx⟩
  have hT : tubeMap K (H.symm y) = y := H.right_inv hy
  have hInv : ContMDiffAt (𝓡 3) sourceModel ∞ h.localInverse y := by
    exact (congrArg (fun p : S3 => ContMDiffAt (𝓡 3) sourceModel ∞ h.localInverse p) hT).mp
      h.contMDiffAt_localInverse
  have hHcont : ContinuousAt H.symm y :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hy)
  have hNear : ∀ᶠ z in 𝓝 y, H.symm z ∈ h.localInverse.target :=
    hHcont.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have hTarget : ∀ᶠ z in 𝓝 y, z ∈ H.target := H.open_target.mem_nhds hy
  have heq : H.symm =ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hNear, hTarget] with z hz ht
    have hzT : tubeMap K (H.symm z) = z := H.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hInv.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- The actual normal coordinate of a knot-complement point cannot be zero. -/
theorem extendedInverse_normal_nezero (K : Representative) (y : S3)
    (hy : y ∈ (extendedImageOpen K : Set S3)) (hyk : y ∉ range K) :
    ((extendedTubularHomeomorph K).symm y).2 ≠ 0 := by
  intro hz
  have hT := (extendedTubularHomeomorph K).right_inv hy
  have he : (extendedTubularHomeomorph K).symm y =
      (((extendedTubularHomeomorph K).symm y).1, (0 : E2)) := Prod.ext rfl hz
  change tubeMap K ((extendedTubularHomeomorph K).symm y) = y at hT
  rw [he, tubeMap_zero] at hT
  exact hyk ⟨_, hT⟩

/-- Actual ambient inverse collar coordinates near the existing exterior boundary. -/
def ambientCollarInverse (K : Representative) : S3 → TorusSource × ℝ :=
  (polarInverseTotal K) ∘ (extendedTubularHomeomorph K).symm

theorem ambientCollarInverse_contMDiffAt (K : Representative) (y : S3)
    (hy : y ∈ (extendedImageOpen K : Set S3)) (hyk : y ∉ range K) :
    ContMDiffAt (𝓡 3) collarModel ∞ (ambientCollarInverse K) y :=
  (polarInverseTotal_contMDiffAt K _ (extendedInverse_normal_nezero K y hy hyk)).comp y
    ((extendedTubularHomeomorph_contMDiffOn_symm K).contMDiffAt
      ((extendedImageOpen K).isOpen.mem_nhds hy))

/-- The literal inverse polar coordinates recover each positive-radius actual collar source. -/
theorem polarInverseTotal_collarSource (K : Representative) (q : TorusSource × ℝ)
    (ht : 0 < tubeRadius K + q.2) : polarInverseTotal K (collarSource K q) = q := by
  have hn : ‖(collarSource K q).2‖ = tubeRadius K + q.2 := by
    simp [collarSource, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hz : (collarSource K q).2 ≠ 0 := norm_pos_iff.mp (hn.symm ▸ ht)
  rw [polarInverseTotal, dite_eq_left hz]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply circleCoordinates_injective
      change circleCoordinates (polarAngle (normalPart ⟨collarSource K q, hz⟩)) = circleCoordinates q.1.2
      rw [circleCoordinates_polarAngle]
      change ‖(collarSource K q).2‖⁻¹ • ((tubeRadius K + q.2) • circleCoordinates q.1.2) =
        circleCoordinates q.1.2
      rw [hn, inv_smul_smul₀ ht.ne']
  · change ‖(collarSource K q).2‖ - tubeRadius K = q.2
    rw [hn]
    ring

/-- The actual smooth ambient inverse recovers the literal half-open collar coordinates. -/
theorem ambientCollarInverse_collar (K : Representative) (q : CollarSource K) :
    ambientCollarInverse K (collar K q : S3) = (q.1, (q.2 : ℝ)) := by
  have hs : collarSource K (q.1, (q.2 : ℝ)) ∈ (extendedDomainOpen K : Set Source) := by
    change ‖(collarSource K (q.1, (q.2 : ℝ))).2‖ < extendedRadius K
    rw [collarSource_norm K _ q.2.2.1]
    have ht := q.2.2.2
    dsimp [collarWidth] at ht
    linarith
  change polarInverseTotal K ((extendedTubularHomeomorph K).symm
    (extendedTubularHomeomorph K (collarSource K (q.1, (q.2 : ℝ))))) = _
  rw [(extendedTubularHomeomorph K).left_inv hs]
  exact polarInverseTotal_collarSource K _
    (add_pos_of_pos_of_nonneg (tubeRadius_pos K) q.2.2.1)

end KnotHolonomy.Family.KnotExteriorPolarCoordinates


