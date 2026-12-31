import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldCoverKeepsItsNativeTangent
open private complement_inclusion_has_invertible_derivative
  from KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms

/-- An off-axis point of the actual uniformization has nonzero normal coordinate. -/
private theorem off_axis_normal_projection_ne_zero {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C) : ASDGeometry.normalProjection z.val ≠ 0 := by
  intro hZero
  apply z.property.2
  apply (C.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z.val) z.property.1).mpr
  have hCover :
      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap ν (ASDGeometry.normalProjection z.val) = 0 := by
    simp [hZero, KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap]
  rw [ASDGeometry.normalUniformizingCoordinates, hCover, map_zero, add_zero]
  simp [ASDGeometry.tangentialProjection, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem the_same_orbifold_cover_keeps_its_actual_native_tangent :
  ∀ (K : Representative) (d : ImmersedDisk K) (ν : ℕ) (G G' : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (C' : ASDGeometry.AdaptedNormalChart G'),
    G'.ambientCharts.atlas = G.ambientCharts.atlas →
    C'.chart = C.chart →
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    ASDGeometry.uniformizingSource G' ν C' = ASDGeometry.uniformizingSource G ν C ∧
    ASDGeometry.uniformizingMap G' ν C' = ASDGeometry.uniformizingMap G ν C ∧
    ASDAdjoint.OffAxisSource (G := G') ν C' = ASDAdjoint.OffAxisSource (G := G) ν C ∧
    ∀ (z : ASDAdjoint.OffAxisSource (G := G') ν C')
      (w : ASDAdjoint.OffAxisSource (G := G) ν C), z.val = w.val →
      ASDAdjoint.coverPoint ν C' z = ASDAdjoint.coverPoint ν C w ∧
      ∀ v : Z, dComp (ASDAdjoint.coverPoint ν C' z) (ASDAdjoint.coverTangent ν C' z v) =
        ASDAdjoint.coverTangent ν C w v := by
  intro K d ν G G' C C' hAtlas hChart P P' Z dComp
  let I := 𝓡 4
  let M := Completion.Ambient d
  let A := G.ambientCharts
  let B := G'.ambientCharts
  have hSource : ASDGeometry.uniformizingSource G' ν C' = ASDGeometry.uniformizingSource G ν C :=
    congrArg (fun c : OpenPartialHomeomorph Z M => ASDGeometry.normalUniformizingCoordinates ν ⁻¹' c.source) hChart
  have hMap : ASDGeometry.uniformizingMap G' ν C' = ASDGeometry.uniformizingMap G ν C :=
    congrArg (fun c : OpenPartialHomeomorph Z M => (c : Z → M) ∘ ASDGeometry.normalUniformizingCoordinates ν) hChart
  have hOff : ASDAdjoint.OffAxisSource (G := G') ν C' = ASDAdjoint.OffAxisSource (G := G) ν C := by
    unfold ASDAdjoint.OffAxisSource
    rw [hSource, hMap]
  refine ⟨hSource, hMap, hOff, ?_⟩
  intro z w hZW
  let f := ASDGeometry.uniformizingMap G' ν C'
  let g := ASDGeometry.uniformizingMap G ν C
  let q' := ASDAdjoint.coverPoint ν C' z
  let q := ASDAdjoint.coverPoint ν C w
  have hPoint : (q' : P) = q := Subtype.ext (by
    change f z.val = g w.val
    exact (congrFun hMap z.val).trans (congrArg g hZW))
  refine ⟨hPoint, ?_⟩
  intro v
  obtain ⟨ambient, hAmbient⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      M A B G.ambientManifold hAtlas
  have hBA : @ContMDiff ℝ _ Z _ _ Z _ I M _ B Z _ _ Z _ I M _ A ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M _ A M _ B ∞ ambient
    rw [hAmbient] at h
    exact h
  have hDiff (p : M) : @MDifferentiableAt ℝ _ Z _ _ Z _ I M _ B Z _ _ Z _ I M _ A id p :=
    @ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ I M _ B Z _ _ Z _ I M _ A id p ∞ hBA (by simp)
  obtain ⟨_, _, hIncl⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      M A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
  let iA (p : P) := @mfderiv ℝ _ Z _ _ Z _ I P (ASDGeometry.complementTopology G)
    (ASDGeometry.complementCharts G) Z _ _ Z _ I M _ A (Subtype.val : P → M) p
  let iB (p : P') := @mfderiv ℝ _ Z _ _ Z _ I P' (ASDGeometry.complementTopology G')
    (ASDGeometry.complementCharts G') Z _ _ Z _ I M _ B (Subtype.val : P' → M) p
  let J (p : M) := @mfderiv ℝ _ Z _ _ Z _ I M _ B Z _ _ Z _ I M _ A (id : M → M) p
  have hInclude (p : P') : (iA p).comp (dComp p) = (J p.val).comp (iB p) := hIncl p
  have hInvA : (iA q').IsInvertible := complement_inclusion_has_invertible_derivative G q'
  have hInvB : (iB q').IsInvertible := complement_inclusion_has_invertible_derivative G' q'
  let dfB (x t : Z) := @mfderiv ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I M _ B f x t
  let dfA (x t : Z) := @mfderiv ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I M _ A f x t
  let dgA (x t : Z) := @mfderiv ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I M _ A g x t
  have hSmooth : @MDifferentiableAt ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I M _ B f z.val :=
    (ASDGeometry.uniformizingMap_contMDiffAt G' ν C' z.property.1
      (off_axis_normal_projection_ne_zero G' ν C' z)).mdifferentiableAt (by simp)
  let v' := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v
  have hChain := @mfderiv_comp ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I M _ B
    Z _ _ Z _ I M _ A f z.val id (hDiff (f z.val)) hSmooth
  have hDeriv : J q'.val (dfB z.val v') = dfA z.val v' :=
    (DFunLike.congr_fun hChain v').symm
  let u := (iB q').inverse (dfB z.val v')
  have hRight := DFunLike.congr_fun (hInclude q') u
  have hLift : dComp q' u = (iA q').inverse (dfA z.val v') := by
    apply hInvA.injective
    rw [hInvA.self_apply_inverse]
    change iA q' (dComp q' u) = J q'.val (iB q' u) at hRight
    rw [hRight, show iB q' u = dfB z.val v' from hInvB.self_apply_inverse _]
    exact hDeriv
  have hDF : dfA z.val v' = dgA w.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm v) := by
    change @mfderiv ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I M _ A f z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
      @mfderiv ℝ _ Z _ _ Z _ I Z _ _ Z _ _ Z _ I M _ A g w.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm v)
    rw [show f = g from hMap, hZW]
  change dComp q' u = (iA q).inverse (dgA w.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm v))
  rw [hLift, hDF, hPoint]

#print axioms the_same_orbifold_cover_keeps_its_actual_native_tangent
end KnotHolonomy.ProofExecution20261113.OriginalASDSameOrbifoldCoverKeepsItsNativeTangent
