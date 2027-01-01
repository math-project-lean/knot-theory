import KnotHolonomy.ContractRevision20261025.NativeActualLocalEndTransportBundle

/-!
A genuine quotient identification and normal lift on the ORIGINAL whole-seam
tube. The inverse original tube's normal coordinate vanishes on the actual
surface; its derivative therefore annihilates the actual surface tangent
range. It detects the original pure normal velocities, so their SAME quotient
classes give an actual two-dimensional equivalence. No lift or transversality
conclusion is supplied as a hypothesis.

The source and target tangent topologies, quotient fibers and original tube
maps are unchanged. The whole-seam target includes the entire original closed
end tube, including time zero and every nonnegative original end time. No tail
cutoff or reparametrization is used. This is a new explicit local supplier;
it does not identify the old background-orthogonal representative with the
original tube lift or replace the original metric/positive convention.

Candidate source, NOT natively executed. Global Hom-section smoothing,
relative gluing, the corresponding normal-map differential/flow, prescribed
end agreement and prescribed-end-preserving shrinking remain subsequent work.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle

attribute [local instance] Complex.finrank_real_complex_fact

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalFunction,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalFunction_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalFunction_surface_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalFunction_surface_eventually_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalFunction_mfderiv_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalCoordinate,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalCoordinate_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalCoordinate_surface_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalInclusion,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalInclusion_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalVelocity,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalVelocity_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalVelocity_original_derivative,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalCoordinate_velocity,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalQuotientMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalQuotientMap_bijective,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalQuotientEquiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamQuotientCoordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamQuotientCoordinates_mkQ,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamQuotientCoordinates_eq_equiv_symm,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalQuotientEquiv_symm_mkQ,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamNormalQuotientContinuousEquiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamQuotientLift,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamQuotientLift_class,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamQuotientLift_original_velocity,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamQuotientLift_background_formula,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamQuotientLift_sub_background_mem_tangent,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift.wholeSeamQuotientLift_closed_end
  ] do
    if env.contains name then
      throwError "Actual whole-seam quotient-lift declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift

variable {K : Representative} {d : ImmersedDisk K}

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The literal normal coordinate of the inverse original whole-seam tube. -/
def wholeSeamNormalFunction (G : Geometry d) (side : Bool) (a : Ambient d) : N2 :=
  ((wholeSeamTubeHomeomorph G side).symm a).1.2

theorem wholeSeamNormalFunction_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, N2) ∞ (wholeSeamNormalFunction G side)
      (wholeSeamTubeHomeomorph G side).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hP : ContMDiff wholeSeamTubeModel 𝓘(ℝ, N2) ∞
      (fun z : Source × SeamTime d => z.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  exact hP.comp_contMDiffOn (wholeSeamTubeHomeomorph_symm_contMDiffOn G side)

/-- The full actual surface-preimage theorem excludes extra surface sheets. -/
theorem wholeSeamNormalFunction_surface_zero (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    wholeSeamNormalFunction G side (surfaceMap d p) = 0 := by
  let H := wholeSeamTubeHomeomorph G side
  have hs : (H.symm (surfaceMap d p)).1 ∈ extendedDomainOpen (endKnot (K := K) side) := by
    have h := H.map_target hp
    rw [wholeSeamTubeHomeomorph_source] at h
    exact h.1
  apply (wholeSeamTube_surface_iff G side (H.symm (surfaceMap d p)) hs).mp
  change H (H.symm (surfaceMap d p)) ∈ range (surfaceMap d)
  rw [H.right_inv hp]
  exact mem_range_self p

theorem wholeSeamNormalFunction_surface_eventually_zero (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (wholeSeamNormalFunction G side ∘ surfaceMap d)
      =ᶠ[𝓝 p] (fun _ : Surface d => (0 : N2)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hopen : IsOpen ((surfaceMap d) ⁻¹' (wholeSeamTubeHomeomorph G side).target) :=
    (wholeSeamTubeHomeomorph G side).open_target.preimage
      G.surfaceEmbedding.isImmersion.contMDiff.continuous
  filter_upwards [hopen.mem_nhds hp] with q hq
  exact wholeSeamNormalFunction_surface_zero G side q hq

/-- Exact product derivative in the original circle/normal/time tangent. -/
theorem wholeSeamNormalFunction_mfderiv_apply (G : Geometry d) (side : Bool)
    (a : Ambient d) (ha : a ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) a,
      mfderiv (𝓡 4) 𝓘(ℝ, N2) (wholeSeamNormalFunction G side) a v =
        (wholeSeamInverseDerivative G side a v).1.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H := wholeSeamTubeHomeomorph G side
  have hH : MDifferentiableAt (𝓡 4) wholeSeamTubeModel H.symm a :=
    ((wholeSeamTubeHomeomorph_symm_contMDiffOn G side).contMDiffAt
      (H.open_target.mem_nhds ha)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 4) sourceModel (Prod.fst ∘ H.symm) a :=
    mdifferentiableAt_fst.comp a hH
  intro v
  change mfderiv (𝓡 4) 𝓘(ℝ, N2)
    (Prod.snd ∘ (Prod.fst ∘ H.symm)) a v = _
  rw [mfderiv_comp_apply a mdifferentiableAt_snd hF,
    mfderiv_comp_apply a mdifferentiableAt_fst hH, mfderiv_snd, mfderiv_fst]
  all_goals rfl

/-- Only the target N2 tangent is canonically identified with its normed model. -/
def wholeSeamNormalCoordinate (G : Geometry d) (side : Bool) (a : Ambient d) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) a →L[ℝ] N2 := by
  letI := G.ambientCharts
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (wholeSeamNormalFunction G side a)).toContinuousLinearMap.comp
    (mfderiv (𝓡 4) 𝓘(ℝ, N2) (wholeSeamNormalFunction G side) a)

theorem wholeSeamNormalCoordinate_apply (G : Geometry d) (side : Bool)
    (a : Ambient d) (ha : a ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) a,
      wholeSeamNormalCoordinate G side a v =
        NormedSpace.fromTangentSpace (𝕜 := ℝ)
          ((wholeSeamTubeHomeomorph G side).symm a).1.2
          (wholeSeamInverseDerivative G side a v).1.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (wholeSeamNormalFunction G side a)
    (mfderiv (𝓡 4) 𝓘(ℝ, N2) (wholeSeamNormalFunction G side) a v) = _
  rw [wholeSeamNormalFunction_mfderiv_apply G side a ha]
  all_goals rfl

/-- Actual annihilation is a conclusion from local constancy and the chain rule. -/
theorem wholeSeamNormalCoordinate_surface_zero (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
      wholeSeamNormalCoordinate G side (surfaceMap d p)
        (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hN := (wholeSeamNormalFunction_contMDiffOn G side).contMDiffAt
    ((wholeSeamTubeHomeomorph G side).open_target.mem_nhds hp)
  have he := wholeSeamNormalFunction_surface_eventually_zero G side p hp
  have hz := he.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, N2))
  rw [mfderiv_const, ContinuousLinearMap.comp_zero] at hz
  intro v
  have hc := mfderiv_comp_apply p (hN.mdifferentiableAt (by simp))
    (G.surfaceEmbedding.isImmersion.contMDiff.mdifferentiableAt (by simp)) v
  rw [hz] at hc
  change NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (wholeSeamNormalFunction G side (surfaceMap d p))
    (mfderiv (𝓡 4) 𝓘(ℝ, N2) (wholeSeamNormalFunction G side) (surfaceMap d p)
      (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v)) = 0
  rw [← hc]
  exact map_zero _

/-- The original normal component, with zero circle and zero time components. -/
def wholeSeamNormalInclusion (z : Source × SeamTime d) :
    N2 →L[ℝ] TangentSpace wholeSeamTubeModel z :=
  (((0 : N2 →L[ℝ] TangentSpace (𝓡 1) z.1.1).prod
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.2).symm.toContinuousLinearMap).prod
      (0 : N2 →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) z.2))

theorem wholeSeamNormalInclusion_apply (z : Source × SeamTime d) (v : N2) :
    wholeSeamNormalInclusion z v =
      ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.2).symm v), 0) := rfl

/-- The exact original normal velocity used by wholeSeamTransport_normal. -/
def wholeSeamNormalVelocity (G : Geometry d) (side : Bool) (a : Ambient d) :
    letI := G.ambientCharts
    N2 →L[ℝ] TangentSpace (𝓡 4) a := by
  letI := G.ambientCharts
  exact (wholeSeamInverseDerivative G side a).inverse.comp
    (wholeSeamNormalInclusion ((wholeSeamTubeHomeomorph G side).symm a))

theorem wholeSeamNormalVelocity_apply (G : Geometry d) (side : Bool)
    (a : Ambient d) :
    letI := G.ambientCharts
    ∀ v : N2,
      wholeSeamNormalVelocity G side a v =
        (wholeSeamInverseDerivative G side a).inverse
          ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ)
            ((wholeSeamTubeHomeomorph G side).symm a).1.2).symm v), 0) := by
  letI := G.ambientCharts
  intro v
  rfl

/-- It is the derivative of the original tube itself, not an auxiliary frame. -/
theorem wholeSeamNormalVelocity_original_derivative (G : Geometry d) (side : Bool)
    (z : Source × SeamTime d)
    (hz : z.1 ∈ extendedDomainOpen (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : N2,
      wholeSeamNormalVelocity G side (wholeSeamTubeMap d side z) v =
        mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side) z
          (wholeSeamNormalInclusion z v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H := wholeSeamTubeHomeomorph G side
  have hzH : z ∈ H.source := by
    rw [wholeSeamTubeHomeomorph_source]
    exact ⟨hz, mem_univ _⟩
  have hH : MDifferentiableAt wholeSeamTubeModel (𝓡 4) H z :=
    (wholeSeamTubeMap_contMDiff G side).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt (𝓡 4) wholeSeamTubeModel H.symm (H z) :=
    ((wholeSeamTubeHomeomorph_symm_contMDiffOn G side).contMDiffAt
      (H.open_target.mem_nhds (H.map_source hzH))).mdifferentiableAt (by simp)
  have he : (H.symm ∘ H) =ᶠ[𝓝 z] id := by
    filter_upwards [H.open_source.mem_nhds hzH] with w hw
    exact H.left_inv hw
  intro v
  change (wholeSeamInverseDerivative G side (H z)).inverse
    (wholeSeamNormalInclusion (H.symm (H z)) v) = _
  apply (wholeSeamInverseDerivative_isInvertible G side (H z)
    (H.map_source hzH)).inverse_apply_eq.mpr
  have hc := mfderiv_comp_apply z hI hH (wholeSeamNormalInclusion z v)
  rw [he.mfderiv_eq, mfderiv_id] at hc
  rw [H.left_inv hzH]
  exact hc

theorem wholeSeamNormalCoordinate_velocity (G : Geometry d) (side : Bool)
    (a : Ambient d) (ha : a ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : N2,
      wholeSeamNormalCoordinate G side a (wholeSeamNormalVelocity G side a v) = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rw [wholeSeamNormalCoordinate_apply G side a ha, wholeSeamNormalVelocity_apply,
    (wholeSeamInverseDerivative_isInvertible G side a ha).self_apply_inverse]
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    ((wholeSeamTubeHomeomorph G side).symm a).1.2).apply_symm_apply v

/-- Original tube-normal velocities passed to the identical actual quotient. -/
def wholeSeamNormalQuotientMap (G : Geometry d) (side : Bool) (p : Surface d) :
    N2 →ₗ[ℝ] ActualNormalQuotient G p := by
  letI := G.ambientCharts
  exact (actualSurfaceTangentRange G p).mkQ.comp
    (wholeSeamNormalVelocity G side (surfaceMap d p)).toLinearMap

theorem wholeSeamNormalQuotientMap_bijective (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    Bijective (wholeSeamNormalQuotientMap G side p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hi : Injective (wholeSeamNormalQuotientMap G side p) := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hzero : (actualSurfaceTangentRange G p).mkQ
        (wholeSeamNormalVelocity G side (surfaceMap d p) v) = 0 := hv
    have hm : wholeSeamNormalVelocity G side (surfaceMap d p) v ∈
        actualSurfaceTangentRange G p :=
      (Submodule.Quotient.mk_eq_zero (actualSurfaceTangentRange G p)).mp hzero
    rcases hm with ⟨u, hu⟩
    have hn := wholeSeamNormalCoordinate_surface_zero G side p hp u
    change mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p u =
      wholeSeamNormalVelocity G side (surfaceMap d p) v at hu
    rw [hu, wholeSeamNormalCoordinate_velocity G side (surfaceMap d p) hp] at hn
    exact hn
  have hdim : Module.finrank ℝ N2 = Module.finrank ℝ (ActualNormalQuotient G p) := by
    rw [actualNormalQuotient_finrank]
    exact finrank_euclideanSpace_fin
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := wholeSeamNormalQuotientMap G side p)).mp hi⟩

def wholeSeamNormalQuotientEquiv (G : Geometry d) (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    N2 ≃ₗ[ℝ] ActualNormalQuotient G p :=
  LinearEquiv.ofBijective (wholeSeamNormalQuotientMap G side p)
    (wholeSeamNormalQuotientMap_bijective G side p hp)

/-- Descent uses proved annihilation of the actual tangent range. -/
def wholeSeamQuotientCoordinates (G : Geometry d) (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    ActualNormalQuotient G p →ₗ[ℝ] N2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualSurfaceTangentRange G p).liftQ
    (wholeSeamNormalCoordinate G side (surfaceMap d p)).toLinearMap (by
      intro v hv
      rcases hv with ⟨u, rfl⟩
      exact wholeSeamNormalCoordinate_surface_zero G side p hp u)

theorem wholeSeamQuotientCoordinates_mkQ (G : Geometry d) (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) (surfaceMap d p),
      wholeSeamQuotientCoordinates G side p hp ((actualSurfaceTangentRange G p).mkQ v) =
        wholeSeamNormalCoordinate G side (surfaceMap d p) v := by
  letI := G.ambientCharts
  intro v
  rfl

theorem wholeSeamQuotientCoordinates_eq_equiv_symm (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (q : ActualNormalQuotient G p) :
    wholeSeamQuotientCoordinates G side p hp q =
      (wholeSeamNormalQuotientEquiv G side p hp).symm q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have he (v : N2) : wholeSeamQuotientCoordinates G side p hp
      (wholeSeamNormalQuotientEquiv G side p hp v) = v := by
    change wholeSeamNormalCoordinate G side (surfaceMap d p)
      (wholeSeamNormalVelocity G side (surfaceMap d p) v) = v
    exact wholeSeamNormalCoordinate_velocity G side (surfaceMap d p) hp v
  have h := he ((wholeSeamNormalQuotientEquiv G side p hp).symm q)
  rwa [LinearEquiv.apply_symm_apply] at h

theorem wholeSeamNormalQuotientEquiv_symm_mkQ (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) (surfaceMap d p),
      (wholeSeamNormalQuotientEquiv G side p hp).symm
        ((actualSurfaceTangentRange G p).mkQ v) =
        wholeSeamNormalCoordinate G side (surfaceMap d p) v := by
  letI := G.ambientCharts
  intro v
  rw [← wholeSeamQuotientCoordinates_eq_equiv_symm, wholeSeamQuotientCoordinates_mkQ]

/-- The genuine equivalence is continuous in the already existing quotient
topology. No norm or new topology is installed on the quotient fiber. -/
def wholeSeamNormalQuotientContinuousEquiv (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    N2 ≃L[ℝ] ActualNormalQuotient G p := by
  letI := G.ambientCharts
  refine { wholeSeamNormalQuotientEquiv G side p hp with
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · change Continuous (fun v : N2 => (actualSurfaceTangentRange G p).mkQ
      (wholeSeamNormalVelocity G side (surfaceMap d p) v))
    exact (actualSurfaceTangentRange G p).continuous_mkQ.comp
      (wholeSeamNormalVelocity G side (surfaceMap d p)).continuous
  · apply (actualSurfaceTangentRange G p).isQuotientMap_mkQ.continuous_iff.mpr
    change Continuous (fun v : TangentSpace (𝓡 4) (surfaceMap d p) =>
      (wholeSeamNormalQuotientEquiv G side p hp).symm
        ((actualSurfaceTangentRange G p).mkQ v))
    have he : (fun v : TangentSpace (𝓡 4) (surfaceMap d p) =>
        (wholeSeamNormalQuotientEquiv G side p hp).symm
          ((actualSurfaceTangentRange G p).mkQ v)) =
        wholeSeamNormalCoordinate G side (surfaceMap d p) :=
      funext (wholeSeamNormalQuotientEquiv_symm_mkQ G side p hp)
    rw [he]
    exact (wholeSeamNormalCoordinate G side (surfaceMap d p)).continuous

/-- The constructed original-tube lift of the identical quotient fiber. -/
def wholeSeamQuotientLift (G : Geometry d) (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    ActualNormalQuotient G p →L[ℝ] TangentSpace (𝓡 4) (surfaceMap d p) := by
  letI := G.ambientCharts
  exact (wholeSeamNormalVelocity G side (surfaceMap d p)).comp
    (wholeSeamNormalQuotientContinuousEquiv G side p hp).symm.toContinuousLinearMap

theorem wholeSeamQuotientLift_class (G : Geometry d) (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (q : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    (actualSurfaceTangentRange G p).mkQ (wholeSeamQuotientLift G side p hp q) = q := by
  letI := G.ambientCharts
  change wholeSeamNormalQuotientEquiv G side p hp
    ((wholeSeamNormalQuotientEquiv G side p hp).symm q) = q
  exact (wholeSeamNormalQuotientEquiv G side p hp).apply_symm_apply q

/-- Every original pure normal velocity is recovered exactly, with no
background-metric orthogonality assumption. -/
theorem wholeSeamQuotientLift_original_velocity (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (v : N2) :
    letI := G.ambientCharts
    wholeSeamQuotientLift G side p hp
      ((actualSurfaceTangentRange G p).mkQ
        (wholeSeamNormalVelocity G side (surfaceMap d p) v)) =
      wholeSeamNormalVelocity G side (surfaceMap d p) v := by
  letI := G.ambientCharts
  change wholeSeamNormalVelocity G side (surfaceMap d p)
    ((wholeSeamNormalQuotientEquiv G side p hp).symm
      (wholeSeamNormalQuotientEquiv G side p hp v)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- A useful explicit formula through the unchanged smooth background lift.
This is a proved correction formula, not an assertion that the two lifts agree. -/
theorem wholeSeamQuotientLift_background_formula (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (q : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    wholeSeamQuotientLift G side p hp q =
      wholeSeamNormalVelocity G side (surfaceMap d p)
        (wholeSeamNormalCoordinate G side (surfaceMap d p)
          (actualNormalQuotientRepresentative G p q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := wholeSeamNormalQuotientEquiv_symm_mkQ G side p hp
    (actualNormalQuotientRepresentative G p q)
  rw [actualNormalQuotientRepresentative_class] at h
  change wholeSeamNormalVelocity G side (surfaceMap d p)
    ((wholeSeamNormalQuotientEquiv G side p hp).symm q) = _
  rw [h]

theorem wholeSeamQuotientLift_sub_background_mem_tangent (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (q : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    wholeSeamQuotientLift G side p hp q - actualNormalQuotientRepresentative G p q ∈
      actualSurfaceTangentRange G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (Submodule.Quotient.mk_eq_zero (actualSurfaceTangentRange G p)).mp
  change (actualSurfaceTangentRange G p).mkQ
    (wholeSeamQuotientLift G side p hp q - actualNormalQuotientRepresentative G p q) = 0
  rw [map_sub, wholeSeamQuotientLift_class,
    actualNormalQuotientRepresentative_class, sub_self]

/-- This supplier applies to the whole ORIGINAL closed end tube. Its target
membership proof includes time zero and every original nonnegative time. -/
theorem wholeSeamQuotientLift_closed_end (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ actualClosedEndTube d side) :
    letI := G.ambientCharts
    ∃ L : ActualNormalQuotient G p →L[ℝ] TangentSpace (𝓡 4) (surfaceMap d p),
      (∀ q, (actualSurfaceTangentRange G p).mkQ (L q) = q) ∧
      ∀ v : N2, L ((actualSurfaceTangentRange G p).mkQ
        (wholeSeamNormalVelocity G side (surfaceMap d p) v)) =
        wholeSeamNormalVelocity G side (surfaceMap d p) v := by
  letI := G.ambientCharts
  have htarget := wholeSeamTube_closed_end_subset_target G side hp
  exact ⟨wholeSeamQuotientLift G side p htarget,
    wholeSeamQuotientLift_class G side p htarget,
    wholeSeamQuotientLift_original_velocity G side p htarget⟩

end KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift
end
