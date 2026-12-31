import KnotHolonomy.Dots.Development.ReferenceConnection.GlobalForm
import KnotHolonomy.Dots.Development.ReferenceConnection.RadialSource

/-! Genuine small radial tori in the fixed open complement and the exact
near-knot normal-form pullback of the constructed global reference form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SmoothTorusDescent

/-- A nonzero actual normal vector strictly inside the tube maps into the knot complement. -/
theorem tubeMap_notMem_knotImage (K : Representative) (p : Source)
    (hp : ‖p.2‖ < tubeRadius K) (hn : p.2 ≠ 0) : tubeMap K p ∉ range K := by
  intro h
  exact hn ((closedTubeMap_mem_knotImage_iff K ⟨p, hp.le⟩).mp h)

/-- The actual small-radius torus map into the fixed open complement. -/
def radialTubePoint (K : Representative) (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
    (q : TorusSource) : Complement K :=
  ⟨tubeMap K (radialSource r q), tubeMap_notMem_knotImage K _
    (by simpa only [radialSource_norm, abs_of_pos hr] using hrR)
    (by intro h; have hn := radialSource_norm r q; rw [h, norm_zero, abs_of_pos hr] at hn;
        exact hr.ne' hn.symm)⟩

@[simp] theorem radialTubePoint_coe (K : Representative) (r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (q : TorusSource) :
    (radialTubePoint K r hr hrR q : S3) = tubeMap K (radialSource r q) := rfl

/-- Genuine smoothness into the existing open-submanifold complement. -/
theorem radialTubePoint_contMDiff (K : Representative) (r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) :
    ContMDiff torusModel (𝓡 3) ∞ (radialTubePoint K r hr hrR) := by
  apply (ContMDiff.subtypeVal_comp_iff (complementOpen K) _).mp
  exact (tubeMap_contMDiff K).comp (radialSource_contMDiff r)

theorem radialTubePoint_mem_puncturedTube (K : Representative) (r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (q : TorusSource) :
    radialTubePoint K r hr hrR q ∈ puncturedTube K := by
  refine ⟨radialSource r q, ?_, rfl⟩
  change ‖(radialSource r q).2‖ < tubeRadius K
  rw [radialSource_norm, abs_of_pos hr]
  exact hrR

/-- The actual global inverse recovers the literal small-radius normal coordinates. -/
theorem tubeInverse_radialTubePoint (K : Representative) (r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (q : TorusSource) :
    tubeInverse K (radialTubePoint K r hr hrR q) = radialSource r q := by
  apply (tubularHomeomorph K).left_inv
  change ‖(radialSource r q).2‖ < tubeRadius K
  rw [radialSource_norm, abs_of_pos hr]
  exact hrR

/-- The literal near-knot torus normal form follows through actual manifold derivatives.
The chosen longitude coefficient is zero; no preferred-longitude identification is asserted. -/
theorem referenceConnection_radialPullback (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K) (q : TorusSource) :
    (referenceConnection K omega (radialTubePoint K r hr hrR q)).comp
      (mfderiv torusModel (𝓡 3) (radialTubePoint K r hr hrR) q) = torusConnection omega 0 q := by
  have hp := radialTubePoint_mem_puncturedTube K r hr hrR q
  have he : tubeInverse K ∘ radialTubePoint K r hr hrR = radialSource r :=
    funext (tubeInverse_radialTubePoint K r hr hrR)
  have hd := mfderiv_comp q
    ((tubeInverse_contMDiffAt K hp).mdifferentiableAt (by simp))
    ((radialTubePoint_contMDiff K r hr hrR q).mdifferentiableAt (by simp))
  rw [he] at hd
  apply ContinuousLinearMap.ext
  intro u
  rw [ContinuousLinearMap.comp_apply, referenceConnection_eq_tube K omega hp]
  change sourceReferenceForm K omega (tubeInverse K (radialTubePoint K r hr hrR q))
    (((mfderiv (𝓡 3) sourceModel (tubeInverse K) (radialTubePoint K r hr hrR q)).comp
      (mfderiv torusModel (𝓡 3) (radialTubePoint K r hr hrR) q)) u) = _
  rw [← hd, tubeInverse_radialTubePoint]
  exact sourceReferenceForm_radialSource K omega r hr hinner q u

end KnotHolonomy.Dots.Development.ReferenceConnection
