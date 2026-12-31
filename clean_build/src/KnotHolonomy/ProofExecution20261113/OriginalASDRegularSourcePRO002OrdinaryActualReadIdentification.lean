import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead

noncomputable section
open Set Function Filter Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification

/-- The twelve actual derivative-of-inverse-chart components used by the
completed original Pa rows are exactly the affine Hom field used by the
native norm estimate, including the full first derivative. Equality is local
on the same chart; no regularity of a moving preferred frame is used. -/
theorem same_actual_ordinary_twelve_read_and_hom_field_have_the_same_first_derivative
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (E : ASDSectors.FramedSU2Bundle disk G)
    (J : ASDAdjoint.Geometry E) :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (hcolor : Module.finrank ℝ ASDAdjoint.AdjointModel = 3)
      (a : ASDGeometry.Complement G) (L : Model 4 ≃L[ℝ] Model 4)
      (O : Set (Model 4)), IsOpen O →
    let c := extChartAt (𝓡 4) a
    let coord := fun z : Model 4 => c a + L z
    let qMap := fun z : Model 4 => c.symm (coord z)
    (∀ z ∈ O, coord z ∈ c.target) →
    ∀ T : ASDAdjoint.CovariantTensor E 1,
    let physical : Model 4 → BodyValue := fun z => WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt
          ℝ (qMap z) (T (qMap z)
            ![mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single r.2 1)]))
        (Fin.cast hcolor.symm r.1))
    let hom := fun z => affineBodyHomRead L
      (anchoredHomRead ASDAdjoint.AdjointModel a T (coord z))
    ∀ z ∈ O, physical z = hom z ∧ fderiv ℝ physical z = fderiv ℝ hom z := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hcolor a L O hO c coord qMap hTarget T physical hom
  have hValues (z : Model 4) (hz : z ∈ O) : physical z = hom z := by
    apply PiLp.ext
    intro r
    exact (same_original_affine_rank_one_read_is_its_actual_twelve_hom_read
      G E J hcolor a L T z (hTarget z hz) r).symm
  intro z hz
  refine ⟨hValues z hz, ?_⟩
  have hNear : physical =ᶠ[𝓝 z] hom := by
    filter_upwards [hO.mem_nhds hz] with w hw
    exact hValues w hw
  exact hNear.fderiv_eq

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
