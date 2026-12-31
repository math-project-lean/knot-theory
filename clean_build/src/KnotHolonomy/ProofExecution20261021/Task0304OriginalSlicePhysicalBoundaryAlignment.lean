import KnotHolonomy.Handoff20261011.TargetConvention
import KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
import KnotHolonomy.Handoff20261011.ProperEmbeddingPersistence
import KnotHolonomy.ProofExecution20261021.Task0304ClassicalSliceMirrorTransport
import KnotHolonomy.ProofExecution20261021.Task0304SameImageBoundaryReparametrization
import KnotHolonomy.ProofExecution20261021.Task0304BallAmbientIsotopyExtension

/-!
# Aligning an original broad slice boundary with the fixed physical boundary

Only the target slice is transported. Its carrier, boundary and genus remain
unchanged. Regularization is applied last, and a genuine circle diffeomorphism
records the resulting boundary clock. No orientation or gluing claim is made.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

open scoped Manifold ContDiff

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSlicePhysicalBoundaryAlignment

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface TwoTermRationalNumerator

private def postcompose_broad
    {S : CompactOrientedSurface.{u}} {K : Representative}
    (w : ClassicalProperSliceSurface S K)
    (Phi : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    ClassicalProperSliceSurface S (K.transDiffeomorph Phi.final) where
  map p := Task0304BallAmbientIsotopyExtension.ballAmbientExtension Phi (w.map p)
  smoothEmbedding := by
    let f := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding w.map w.smoothEmbedding
    exact (f.transDiffeomorph
      (Task0304BallAmbientIsotopyExtension.ballAmbientExtension Phi)).isSmoothEmbedding
  boundary_eq := by
    intro z
    rw [w.boundary_eq]
    change Task0304BallAmbientIsotopyExtension.ballAmbientExtension Phi (K z : E4) =
      (Phi.final (K z) : E4)
    exact Task0304BallAmbientIsotopyExtension.apply_sphere Phi (K z)
  closedBall := by
    intro p
    rw [Task0304BallAmbientIsotopyExtension.norm_apply]
    exact w.closedBall p
  spherePreimage := by
    simpa only [Task0304BallAmbientIsotopyExtension.norm_apply] using w.spherePreimage

private theorem mirror_twice (z : S3) :
    spherePlaneMirror (spherePlaneMirror z) = z := by
  apply Subtype.ext
  change ambientPlaneMirror (ambientPlaneMirror (z : E4)) = (z : E4)
  ext i
  fin_cases i <;> simp [ambientPlaneMirror_apply]

private theorem mirror_target (m : ℕ) (z : Circle) :
    spherePlaneMirror (targetRepresentative m z) = sourceEndpointRepresentative m z := by
  rw [targetRepresentative_literal_mirror]
  exact mirror_twice (sourceEndpointRepresentative m z)

/-- Every original broad slice surface is aligned on the same carrier with the
bare physical boundary, with its actual smooth boundary clock as output. -/
theorem original_slice_physical_boundary_alignment
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) :
    ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
      (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle), ∀ z : Circle,
      v.embedding (w.surface.boundary.map (e z)) =
        (OrientedSphereChart.embedding (finalBoundary m hm z) :
          KnotHolonomy.Dots.SharedGeometry.E4) := by
  have hk := w.knot_eq
  change mk w.representative = mk (targetRepresentative m) at hk
  obtain ⟨Phiw, hPhiw⟩ :=
    (mk_eq_mk_iff w.representative (targetRepresentative m)).mp hk
  obtain ⟨Phia, hPhia⟩ := actual_sourceEndpoint_ambientEquiv m h2
  let Omega := originalSphereMotion m hm
  let K1 : Representative := w.representative.transDiffeomorph Phiw.final
  let w1 : ClassicalProperSliceSurface w.surface K1 := postcompose_broad w.proper Phiw
  let K2 : Representative := Task0304ClassicalSliceMirrorTransport.mirroredRepresentative K1
  let w2 : ClassicalProperSliceSurface w.surface K2 :=
    Task0304ClassicalSliceMirrorTransport.classicalProperSliceSurface_mirror w1
  let K3 : Representative := K2.transDiffeomorph Phia.symm.final
  let w3 : ClassicalProperSliceSurface w.surface K3 := postcompose_broad w2 Phia.symm
  let Kprime : Representative := K3.transDiffeomorph Omega.final
  let w4 : ClassicalProperSliceSurface w.surface Kprime := postcompose_broad w3 Omega
  let bareBeta : Representative :=
    (OrientedDoubleTwistEmbedding.actualRepresentative m).transDiffeomorph Omega.final
  have h1 : Set.range K1 = Set.range (targetRepresentative m) := by
    calc
      Set.range K1 = Phiw.final '' Set.range w.representative :=
        TauCeti.SmoothEmbedding.range_transDiffeomorph w.representative Phiw.final
      _ = Set.range (targetRepresentative m) := hPhiw
  have h2range : Set.range K2 = Set.range (sourceEndpointRepresentative m) := by
    calc
      Set.range K2 = spherePlaneMirror '' Set.range K1 :=
        TauCeti.SmoothEmbedding.range_transDiffeomorph K1 spherePlaneMirror
      _ = spherePlaneMirror '' Set.range (targetRepresentative m) :=
        congrArg (fun U : Set S3 => spherePlaneMirror '' U) h1
      _ = Set.range (sourceEndpointRepresentative m) := by
        rw [← Set.range_comp]
        exact congrArg Set.range (funext (fun z => mirror_target m z))
  have h3 : Set.range K3 =
      Set.range (OrientedDoubleTwistEmbedding.actualRepresentative m) := by
    calc
      Set.range K3 = Phia.symm.final '' Set.range K2 :=
        TauCeti.SmoothEmbedding.range_transDiffeomorph K2 Phia.symm.final
      _ = Phia.final.symm '' Set.range (sourceEndpointRepresentative m) := by
        rw [h2range, TauCeti.Diffeotopy.final_symm]
      _ = Set.range (OrientedDoubleTwistEmbedding.actualRepresentative m) := by
        rw [← hPhia]
        exact Phia.final.symm_image_image _
  have hfinal : Set.range Kprime = Set.range bareBeta := by
    calc
      Set.range Kprime = Omega.final '' Set.range K3 :=
        TauCeti.SmoothEmbedding.range_transDiffeomorph K3 Omega.final
      _ = Omega.final '' Set.range (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
        congrArg (fun U : Set S3 => Omega.final '' U) h3
      _ = Set.range bareBeta :=
        (TauCeti.SmoothEmbedding.range_transDiffeomorph
          (OrientedDoubleTwistEmbedding.actualRepresentative m) Omega.final).symm
  obtain ⟨_, _, v, _, _⟩ :=
    KnotHolonomy.Handoff20261011.ProperEmbeddingPersistence.exists_native_regularization w4
  obtain ⟨e, he⟩ :=
    Task0304SameImageBoundaryReparametrization.representative_reparametrization_of_range_eq
      bareBeta Kprime hfinal.symm
  refine ⟨Kprime, v, e, ?_⟩
  intro z
  rw [v.boundary_eq]
  change (Kprime (e z) : E4) =
    (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)
  rw [he z]
  change (Omega.final (OrientedDoubleTwistEmbedding.actualRepresentative m z) : E4) =
    (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)
  exact congrArg (fun q : S3 => (q : E4)) (originalSphereMotion_final_boundary m hm z)

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSlicePhysicalBoundaryAlignment
