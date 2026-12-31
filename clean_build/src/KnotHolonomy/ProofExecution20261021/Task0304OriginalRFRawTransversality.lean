import KnotHolonomy.ProofExecution20261021.Task0304OriginalW0SeparatedBallFamily
import KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
import Batteries.Tactic.OpenPrivate
import KnotHolonomy.ProofExecution20261021.Task0304PositiveCompactificationTransverse
import KnotHolonomy.ProofExecution20261021.Task0304AmbientSphereRadialOrthogonality
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedCutLevelRegularity
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedNativeAtlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import KnotHolonomy.Handoff20261011.TargetSeifertPairing
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Order.Basic

/-! Development source with a complete draft proof of the actual all-RF raw
transversality consumer. All original ONE-factory fields are preserved. This
source has not yet been executed or accepted in Lean in this batch. -/
noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality
open Set Function Filter Asymptotics Topology Manifold IsManifold
open KnotHolonomy.Geometry SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open Task0304ActualPacketNormalPlanes
open Task0304BallSafeDependentPacket
open Task0304PositiveCompactificationTransverse
open Task0304AmbientSphereRadialOrthogonality
open SurfaceRegularSublevelAtlas Task0304OriginalSurfaceRetainedNativeAtlas
open Task0304OriginalSurfaceRetainedCutLevelRegularity
open Task0304OriginalW0SeparatedBallFamily Task0304CompactTransverseSecant
open private packet_cut_and_inclusion from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
variable {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
  {w : ClassicalSliceWitness.{u} (targetKnot m)}

/-- The physical carrier is literally the original positive carrier. -/
private theorem physical_carrier_defeq (P : BallSafeChosenPacket m hm h2 w) :
    P.SF.core.carrier = PositiveCarrier m hm := rfl

/-- The actual bare physical F map, without an ambient motion. -/
private theorem physical_map_defeq (P : BallSafeChosenPacket m hm h2 w)
    (p : P.SF.core.carrier) :
    P.iF p = OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val := rfl

def rawV (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    KnotHolonomy.Unknotting.SphereChart.E4 :=
  -fderiv ℝ OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val
    (positiveUnitNormal m hm p)

private theorem negative_offset_hasDerivAt
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    HasDerivAt
      (fun t : ℝ => OrientedSphereChart.ambientMap
        (TargetSeifertPairing.rawNormalOffset m hm (-t) p))
      (rawV P p) 0 := by
  have hr : HasDerivAt
      (fun t : ℝ => TargetSeifertPairing.rawNormalOffset m hm (-t) p)
      (-positiveUnitNormal m hm p) 0 := by
    simpa [TargetSeifertPairing.rawNormalOffset] using
      (((hasDerivAt_id (0 : ℝ)).neg).smul_const
        (positiveUnitNormal m hm p)).const_add (p : PositiveCarrier m hm).val
  have hA : HasFDerivAt OrientedSphereChart.ambientMap
      (fderiv ℝ OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val)
      (TargetSeifertPairing.rawNormalOffset m hm (-0) p) := by
    simpa only [TargetSeifertPairing.rawNormalOffset,neg_zero,zero_smul,add_zero] using
      (OrientedSphereChart.ambientMap_contDiff.differentiable (by simp)
        (p : PositiveCarrier m hm).val).hasFDerivAt
  simpa only [rawV,map_neg,Function.comp_def] using! hA.comp_hasDerivAt 0 hr

private theorem negative_velocity_radial_orthogonal
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    ⟪P.iF p,rawV P p⟫_ℝ = 0 := by
  rw [physical_map_defeq]
  change ⟪OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val,
    -fderiv ℝ OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val
      (positiveUnitNormal m hm p)⟫_ℝ = 0
  rw [inner_neg_right,ambientMap_fderiv_radial_orthogonal,neg_zero]

/-- Nonmembership concerns the actual physical F differential, before any
identification with the tangent plane of the rounded Sigma. -/
private theorem negative_velocity_not_in_physical_range
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    rawV P p ∉ Set.range (mvfderiv boundaryModel P.iF p) := by
  rintro ⟨v,hv⟩
  apply positive_compactification_transverse m hm (p : PositiveCarrier m hm) (-v)
  change fderiv ℝ OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val
      (positiveUnitNormal m hm p) = mvfderiv boundaryModel P.iF p (-v)
  rw [map_neg,hv]
  simp only [rawV,neg_neg]

/-- A vanishing normal secant ratio annihilates the actual within derivative.
The secant hypothesis is supplied by the already proved actual W0 secant
estimate after substituting literal physical F chords. -/
private theorem secant_annihilates_within_derivative
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x : E) (S : Set E) (L : E →L[ℝ] F)
    (alpha : F →L[ℝ] ℝ)
    (hg : HasFDerivWithinAt g L S x)
    (hUnique : UniqueDiffWithinAt ℝ S x)
    (hsecant : ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ y ∈ S, ‖g y - g x‖ < delta →
        |alpha (g y - g x)| ≤ eta * ‖g y - g x‖) :
    alpha.comp L = 0 := by
  have hsmall :
      (fun y => alpha (g y - g x)) =o[𝓝[S] x] (fun y => g y - g x) := by
    rw [Asymptotics.isLittleO_iff]
    intro eta heta
    obtain ⟨delta,hdelta,hbound⟩ := hsecant eta heta
    have hnear := hg.continuousWithinAt.tendsto.eventually
      (Metric.ball_mem_nhds (g x) hdelta)
    filter_upwards [self_mem_nhdsWithin,hnear] with y hy hgy
    have hdist : ‖g y - g x‖ < delta := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hgy
    simpa only [Real.norm_eq_abs] using hbound y hy hdist
  have hsmall_coord :
      (fun y => alpha (g y - g x)) =o[𝓝[S] x] (fun y => y - x) :=
    hsmall.trans_isBigO hg.isBigO_sub
  have hScalar :
      HasFDerivWithinAt (fun y => alpha (g y - g x)) (alpha.comp L) S x := by
    have hSub : HasFDerivWithinAt (fun y => g y - g x) L S x :=
      hg.sub_const (g x)
    have hAlpha : HasFDerivAt (fun v : F => alpha v) alpha (g x - g x) :=
      alpha.hasFDerivAt
    simpa only [Function.comp_def] using
      hAlpha.comp_hasFDerivWithinAt x hSub
  have hZero :
      HasFDerivWithinAt (fun y => alpha (g y - g x)) (0 : E →L[ℝ] ℝ) S x := by
    apply hasFDerivWithinAt_iff_isLittleO.mpr
    simpa using hsmall_coord
  exact hUnique.eq hScalar hZero

/-- Two independent scalar equations cut out the actual physical tangent plane. -/
private theorem raw_alpha_ne_zero
    (T : Submodule ℝ E4) (hTdim : Module.finrank ℝ T = 2)
    (alpha : E4 →L[ℝ] ℝ) (hAlpha : alpha ≠ 0)
    (p nu v : E4)
    (hTAlpha : T ≤ alpha.toLinearMap.ker)
    (hTp : ∀ w ∈ T, ⟪p,w⟫_ℝ = 0)
    (hAlphaNu : alpha nu = 0) (hNu : ⟪p,nu⟫_ℝ < 0)
    (hvp : ⟪p,v⟫_ℝ = 0) (hvT : v ∉ T) :
    alpha v ≠ 0 := by
  classical
  have hNuNe : ⟪p,nu⟫_ℝ ≠ 0 := ne_of_lt hNu
  obtain ⟨w,hw⟩ : ∃ w : E4, alpha w ≠ 0 := by
    by_contra h
    apply hAlpha
    ext w
    change alpha w = 0
    by_contra hw
    exact h ⟨w,hw⟩
  let L : E4 →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w => (alpha w,⟪p,w⟫_ℝ)
      map_add' := by
        intro a b
        apply Prod.ext <;> simp [inner_add_right]
      map_smul' := by
        intro a b
        apply Prod.ext <;> simp [inner_smul_right] }
  have hSurj : Function.Surjective L := by
    rintro ⟨a,b⟩
    refine ⟨(a / alpha w) • w +
      ((b - (a / alpha w) * ⟪p,w⟫_ℝ) / ⟪p,nu⟫_ℝ) • nu,?_⟩
    apply Prod.ext
    · change alpha ((a / alpha w) • w +
        ((b - (a / alpha w) * ⟪p,w⟫_ℝ) / ⟪p,nu⟫_ℝ) • nu) = a
      simp only [map_add,map_smul,smul_eq_mul,hAlphaNu,mul_zero,add_zero]
      exact div_mul_cancel₀ a hw
    · change ⟪p,(a / alpha w) • w +
        ((b - (a / alpha w) * ⟪p,w⟫_ℝ) / ⟪p,nu⟫_ℝ) • nu⟫_ℝ = b
      simp only [inner_add_right,real_inner_smul_right]
      rw [div_mul_cancel₀ _ hNuNe]
      ring
  have hRange : L.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hE4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have hPair : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hRank := LinearMap.finrank_range_add_finrank_ker L
  rw [hRange,_root_.finrank_top,hPair,hE4] at hRank
  have hKer : Module.finrank ℝ L.ker = 2 := by omega
  have hTker : T ≤ L.ker := by
    intro t ht
    change L t = 0
    apply Prod.ext
    · change alpha t = 0
      exact hTAlpha ht
    · change ⟪p,t⟫_ℝ = 0
      exact hTp t ht
  have hEq : T = L.ker :=
    Submodule.eq_of_le_of_finrank_eq hTker (hTdim.trans hKer.symm)
  intro hv
  apply hvT
  rw [hEq]
  change L v = 0
  apply Prod.ext
  · exact hv
  · exact hvp


private theorem physical_derivative_chain
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    mvfderiv boundaryModel P.iF p =
      (fderiv ℝ OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val).comp
        (mvfderiv boundaryModel
          (fun q : P.SF.core.carrier => (q : PositiveCarrier m hm).val) p) := by
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  let inc : P.SF.core.carrier → OrientedSphereChart.R3 :=
    fun q => (q : PositiveCarrier m hm).val
  have hinc : ContMDiff boundaryModel 𝓘(ℝ,OrientedSphereChart.R3) ∞ inc :=
    (positiveInclusion_isSmoothEmbedding m hm).contMDiff
  have hA : ContMDiff 𝓘(ℝ,OrientedSphereChart.R3)
      𝓘(ℝ,OrientedSphereChart.E4) ∞ OrientedSphereChart.ambientMap :=
    OrientedSphereChart.ambientMap_contDiff.contMDiff
  apply ContinuousLinearMap.ext
  intro v
  change mvfderiv boundaryModel (OrientedSphereChart.ambientMap ∘ inc) p v =
    fderiv ℝ OrientedSphereChart.ambientMap (inc p)
      (mvfderiv boundaryModel inc p v)
  rw [mvfderiv_comp_apply
    (I := 𝓘(ℝ,OrientedSphereChart.R3)) (I' := boundaryModel) p
    (hA.mdifferentiableAt (by simp)) (hinc.mdifferentiableAt (by simp)) v,
    mvfderiv_eq_fderiv]
  rfl

private theorem physical_derivative_injective
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    Injective (mvfderiv boundaryModel P.iF p) := by
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  let inc : P.SF.core.carrier → OrientedSphereChart.R3 :=
    fun q => (q : PositiveCarrier m hm).val
  have hrawmf : Injective
      (mfderiv boundaryModel 𝓘(ℝ,OrientedSphereChart.R3) inc p) :=
    (positiveInclusion_isSmoothEmbedding m hm).isImmersion.mfderiv_injective
      (by simp) p
  have hraw : Injective (mvfderiv boundaryModel inc p) := by
    change Injective
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (inc p)).toContinuousLinearMap.comp
        (mfderiv boundaryModel 𝓘(ℝ,OrientedSphereChart.R3) inc p))
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (inc p)).injective.comp hrawmf
  rw [physical_derivative_chain]
  exact (OrientedSphereChart.ambientMap_fderiv_injective
    (p : PositiveCarrier m hm).val).comp hraw

/-- Dimension of the range of the actual bare physical F differential. -/
private theorem physical_range_finrank_two
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier) :
    Module.finrank ℝ ((mvfderiv boundaryModel P.iF p).toLinearMap.range) = 2 := by
  calc
    Module.finrank ℝ ((mvfderiv boundaryModel P.iF p).toLinearMap.range) =
        Module.finrank ℝ (TangentSpace boundaryModel p) :=
      LinearMap.finrank_range_of_inj
        (f := (mvfderiv boundaryModel P.iF p).toLinearMap)
        (physical_derivative_injective P p)
    _ = Module.finrank ℝ Plane :=
      (tangentSpaceCastModel boundaryModel p).toLinearEquiv.finrank_eq
    _ = 2 := by simp only [Plane,finrank_euclideanSpace_fin]

/-- Every actual physical tangent vector is annihilated by the radial covector. -/
private theorem physical_range_radial_annihilated
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier)
    (v : KnotHolonomy.Unknotting.SphereChart.E4)
    (hv : v ∈ (mvfderiv boundaryModel P.iF p).toLinearMap.range) :
    ⟪P.iF p,v⟫_ℝ = 0 := by
  rcases hv with ⟨t,rfl⟩
  rw [physical_derivative_chain]
  change ⟪OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val,
    fderiv ℝ OrientedSphereChart.ambientMap (p : PositiveCarrier m hm).val
      (mvfderiv boundaryModel
        (fun q : P.SF.core.carrier => (q : PositiveCarrier m hm).val) p t)⟫_ℝ = 0
  exact ambientMap_fderiv_radial_orthogonal _ _


/-- Actual physical data reduce nonzero raw evaluation to the one remaining
physical-differential annihilation result. This private assembly lemma does not
add an assumption to the final ONE-factory contract. -/
private theorem actual_raw_nonzero_from_annihilation
    (P : BallSafeChosenPacket m hm h2 w) (p : P.SF.core.carrier)
    (alpha : E4 →L[ℝ] ℝ) (hAlpha : alpha ≠ 0) (nu : E4)
    (hAlphaNu : alpha nu = 0) (hNu : ⟪P.iF p,nu⟫_ℝ < 0)
    (hAnn : alpha.comp (mvfderiv boundaryModel P.iF p) = 0) :
    alpha (rawV P p) ≠ 0 := by
  let T : Submodule ℝ E4 := (mvfderiv boundaryModel P.iF p).toLinearMap.range
  have hTAlpha : T ≤ alpha.toLinearMap.ker := by
    rintro v ⟨t,rfl⟩
    change alpha (mvfderiv boundaryModel P.iF p t) = 0
    have ht := congrArg (fun L : TangentSpace boundaryModel p →L[ℝ] ℝ => L t) hAnn
    simpa only [ContinuousLinearMap.comp_apply,_root_.zero_apply] using ht
  apply raw_alpha_ne_zero T (physical_range_finrank_two P p) alpha hAlpha
    (P.iF p) nu (rawV P p) hTAlpha
    (fun v hv => physical_range_radial_annihilated P p v hv) hAlphaNu hNu
    (negative_velocity_radial_orthogonal P p)
  rintro ⟨t,ht⟩
  exact negative_velocity_not_in_physical_range P p ⟨t,ht⟩
/-- The already supplied chord estimate annihilates the derivative in the
actual native halfplane model, including its native boundary. -/
private theorem halfplane_secant_annihilates_mfderiv
    {M : Type u} [TopologicalSpace M] [ChartedSpace HalfPlane M]
    [IsManifold boundaryModel ∞ M]
    (i : M → KnotHolonomy.Unknotting.SphereChart.E4)
    (hi : ContMDiff boundaryModel 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) ∞ i)
    (A : M → (KnotHolonomy.Unknotting.SphereChart.E4 →L[ℝ] ℝ))
    (hsecant : ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ p q : M, ‖i q - i p‖ < delta →
        |A p (i q - i p)| ≤ eta * ‖i q - i p‖) :
    ∀ p : M, (A p).comp
      (mfderiv boundaryModel 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) i p) = 0 := by
  intro p
  let phi := extChartAt boundaryModel p
  let q0 := phi p
  let S : Set Plane := Set.range boundaryModel
  let g : Plane → KnotHolonomy.Unknotting.SphereChart.E4 :=
    writtenInExtChartAt boundaryModel 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) p i
  let L : Plane →L[ℝ] KnotHolonomy.Unknotting.SphereChart.E4 :=
    fderivWithin ℝ g S q0
  have hmd : MDifferentiableAt boundaryModel
      𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) i p :=
    (hi p).mdifferentiableAt (by simp)
  have hL : mfderiv boundaryModel
      𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) i p = L := by
    simpa only [L,g,S,q0,phi] using hmd.mfderiv_abuse
  have hq0 : q0 ∈ S :=
    extChartAt_target_subset_range p (mem_extChartAt_target p)
  have hUnique : UniqueDiffWithinAt ℝ S q0 := boundaryModel.uniqueDiffOn q0 hq0
  have hg : HasFDerivWithinAt g L S q0 := by
    have h := (contMDiffAt_iff.mp (hi p)).2
    exact (h.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hqinv : phi.symm q0 = p := extChartAt_to_inv p
  have hChartSecant : ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ y ∈ S, ‖g y - g q0‖ < delta →
        |A p (g y - g q0)| ≤ eta * ‖g y - g q0‖ := by
    intro eta heta
    obtain ⟨delta,hdelta,hbound⟩ := hsecant eta heta
    refine ⟨delta,hdelta,?_⟩
    intro y hy hdist
    have hchord : g y - g q0 = i (phi.symm y) - i p := by
      change i (phi.symm y) - i (phi.symm q0) = i (phi.symm y) - i p
      rw [hqinv]
    rw [hchord] at hdist ⊢
    exact hbound p (phi.symm y) hdist
  rw [hL]
  exact secant_annihilates_within_derivative g q0 S L (A p) hg hUnique hChartSecant

/-- A direct instantiation on the actual literal retained RF subtype. The
native source structure and its actual inclusion smoothness come from
original_surface_retained_native_atlas. This does not identify a Sigma atlas. -/
private theorem actual_rf_native_map_annihilated
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    [ChartedSpace HalfPlane ↥P.RF] [IsManifold boundaryModel ∞ ↥P.RF]
    (hinc : ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val : ↥P.RF → P.SF.core.carrier))
    (A : ↥P.RF → (KnotHolonomy.Unknotting.SphereChart.E4 →L[ℝ] ℝ))
    (hsecant : ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ p q : ↥P.RF, ‖P.iF q.val - P.iF p.val‖ < delta →
        |A p (P.iF q.val - P.iF p.val)| ≤ eta * ‖P.iF q.val - P.iF p.val‖) :
    ∀ p : ↥P.RF, (A p).comp
      (mfderiv boundaryModel 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4)
        (fun q : ↥P.RF => P.iF q.val) p) = 0 := by
  letI : Fact
      (Module.finrank ℝ KnotHolonomy.Unknotting.SphereChart.E4 = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hSphere : ContMDiff (𝓡 3)
      𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) ∞
      ((↑) : KnotHolonomy.Unknotting.SphereChart.S3 →
        KnotHolonomy.Unknotting.SphereChart.E4) :=
    contMDiff_coe_sphere (n := 3)
  have hiF : ContMDiff boundaryModel
      𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) ∞ P.iF :=
    hSphere.comp P.FF.embedding.contMDiff
  have hiRF : ContMDiff boundaryModel
      𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) ∞
      (fun q : ↥P.RF => P.iF q.val) := hiF.comp hinc
  exact halfplane_secant_annihilates_mfderiv
    (fun q : ↥P.RF => P.iF q.val) hiRF A hsecant


/-- The actual inherited interior charts make the original interior inclusion
have identity manifold derivative. This uses the proved physical chart germ. -/
private theorem interior_inclusion_mfderiv_id
    {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
    [IsManifold boundaryModel ∞ S] (p : SurfaceInterior S) :
    mfderiv ordinaryModel boundaryModel (Subtype.val : SurfaceInterior S → S) p =
      ContinuousLinearMap.id ℝ Plane := by
  let f : SurfaceInterior S → S := Subtype.val
  have hmd : MDifferentiableAt ordinaryModel boundaryModel f p :=
    interior_inclusion_contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hg : writtenInExtChartAt ordinaryModel boundaryModel p f =ᶠ[
      𝓝 (extChartAt ordinaryModel p p)] (id : Plane → Plane) := by
    simpa only [f,ordinaryModel,extChartAt,interior_chartAt,Function.comp_def,mfld_simps]
      using interior_inclusion_coordinates_eventuallyEq p
  have hd : fderivWithin ℝ (writtenInExtChartAt ordinaryModel boundaryModel p f)
      (Set.range ordinaryModel) (extChartAt ordinaryModel p p) =
        ContinuousLinearMap.id ℝ Plane := by
    rw [show Set.range ordinaryModel = Set.univ by simp [ordinaryModel],
      fderivWithin_univ,hg.fderiv_eq,fderiv_id]
  change mfderiv ordinaryModel boundaryModel f p = ContinuousLinearMap.id ℝ Plane
  rw [hmd.mfderiv_abuse,hd]

private theorem interior_inclusion_mfderiv_bijective
    {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
    [IsManifold boundaryModel ∞ S] (p : SurfaceInterior S) :
    Function.Bijective
      (mfderiv ordinaryModel boundaryModel (Subtype.val : SurfaceInterior S → S) p) := by
  let f : SurfaceInterior S → S := Subtype.val
  have hmd : MDifferentiableAt ordinaryModel boundaryModel f p :=
    interior_inclusion_contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hCoord : writtenInExtChartAt ordinaryModel boundaryModel p f =ᶠ[
      𝓝 (extChartAt ordinaryModel p p)] (id : Plane → Plane) := by
    simpa only [f,ordinaryModel,extChartAt,interior_chartAt,Function.comp_def,mfld_simps]
      using interior_inclusion_coordinates_eventuallyEq p
  have hRange : Set.range ordinaryModel = Set.univ := by simp [ordinaryModel]
  have hD : fderivWithin ℝ (writtenInExtChartAt ordinaryModel boundaryModel p f)
      (Set.range ordinaryModel) (extChartAt ordinaryModel p p) =
        ContinuousLinearMap.id ℝ Plane := by
    rw [hRange,fderivWithin_univ,hCoord.fderiv_eq]
    exact fderiv_id
  change Function.Bijective (mfderiv ordinaryModel boundaryModel f p)
  rw [hmd.mfderiv,hD,ContinuousLinearMap.id_comp]
  exact (tangentSpaceCastModel boundaryModel (p : S)).symm.bijective.comp
    (tangentSpaceCastModel ordinaryModel p).bijective

/-- Native regular-sublevel inclusion has a surjective actual differential
into the unchanged original surface, including the retained cut boundary. -/
private theorem native_sublevel_original_inclusion_mfderiv_surjective
    {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
    [IsManifold boundaryModel ∞ S]
    (h : C^∞⟮boundaryModel,S;𝓘(ℝ),ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → h p = 1)
    (d : ℝ) (hd : d < 1) (hRegular : ∀ p : S, h p = d → ¬IsCritical h p) :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    letI := native_sublevel_isManifold h hBoundary d hd hRegular
    ∀ p : Sublevel h d,
      Function.Surjective
        (mfderiv boundaryModel boundaryModel (Subtype.val : Sublevel h d → S) p) := by
  letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
  letI := native_sublevel_isManifold h hBoundary d hd hRegular
  let j := sublevelToInterior h hBoundary d hd
  have hjSmooth : ContMDiff boundaryModel ordinaryModel ∞ j :=
    native_sublevel_inclusion_contMDiff h hBoundary d hd hRegular
  intro p
  have hjInj : Function.Injective (mfderiv boundaryModel ordinaryModel j p) :=
    (native_sublevel_inclusion_isImmersion h hBoundary d hd hRegular p).mfderiv_injective
      (by simp)
  have hOuterInj : Function.Injective
      (mfderiv ordinaryModel boundaryModel (Subtype.val : SurfaceInterior S → S) (j p)) :=
    (interior_inclusion_mfderiv_bijective (j p)).1
  have hChain := mfderiv_comp p
    (interior_inclusion_contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    (hjSmooth.contMDiffAt.mdifferentiableAt (by simp))
  change mfderiv boundaryModel boundaryModel (Subtype.val : Sublevel h d → S) p =
    (mfderiv ordinaryModel boundaryModel (Subtype.val : SurfaceInterior S → S) (j p)).comp
      (mfderiv boundaryModel ordinaryModel j p) at hChain
  have hInj : Function.Injective
      (mfderiv boundaryModel boundaryModel (Subtype.val : Sublevel h d → S) p) := by
    rw [hChain]
    exact hOuterInj.comp hjInj
  exact LinearMap.surjective_of_injective
    (f := (mfderiv boundaryModel boundaryModel (Subtype.val : Sublevel h d → S) p).toLinearMap)
    hInj

/-- The actual all-RF secant estimate annihilates the unchanged original
physical derivative. The native RF package is constructed from its original
regular cut; no desired tangent identity is an input. -/
private theorem actual_rf_secant_annihilates_original_physical_derivative
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (haF : 0 < P.aF) (haFeps : P.aF < P.epsF)
    (A : ↥P.RF → (KnotHolonomy.Unknotting.SphereChart.E4 →L[ℝ] ℝ))
    (hsecant : ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ p q : ↥P.RF, ‖P.iF q.val - P.iF p.val‖ < delta →
        |A p (P.iF q.val - P.iF p.val)| ≤ eta * ‖P.iF q.val - P.iF p.val‖) :
    ∀ p : ↥P.RF, (A p).comp (mvfderiv boundaryModel P.iF p.val) = 0 := by
  obtain ⟨eta,heta,hetaa,hetaeps,D,hD,hValue,hRetained,
      hb,hRegular,hNative,hCompact,hBoundary,hInterior,hinc⟩ :=
    original_surface_retained_native_atlas P.SF
      (Diffeomorph.refl (I := 𝓡 1) (M := Circle) (n := ∞)) P.aF haF haFeps
  letI : ChartedSpace HalfPlane ↥P.RF :=
    nativeSublevelChartedSpace P.fF P.bcF.1 (1-P.aF) hb hRegular
  letI : IsManifold boundaryModel ∞ ↥P.RF := hNative
  have hincRF : ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val : ↥P.RF → P.SF.core.carrier) := hinc
  have hNativeZero := actual_rf_native_map_annihilated m hm h2 w P hincRF A hsecant
  have hSurj := native_sublevel_original_inclusion_mfderiv_surjective
    P.fF P.bcF.1 (1-P.aF) hb hRegular
  letI : Fact
      (Module.finrank ℝ KnotHolonomy.Unknotting.SphereChart.E4 = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hSphere : ContMDiff (𝓡 3)
      𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) ∞
      ((↑) : KnotHolonomy.Unknotting.SphereChart.S3 →
        KnotHolonomy.Unknotting.SphereChart.E4) :=
    contMDiff_coe_sphere (n := 3)
  have hiF : ContMDiff boundaryModel
      𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) ∞ P.iF :=
    hSphere.comp P.FF.embedding.contMDiff
  intro p
  have hChain := mfderiv_comp p
    (hiF.contMDiffAt.mdifferentiableAt (by simp))
    (hincRF.contMDiffAt.mdifferentiableAt (by simp))
  change mfderiv boundaryModel 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4)
      (fun q : ↥P.RF => P.iF q.val) p =
    (mfderiv boundaryModel 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) P.iF p.val).comp
      (mfderiv boundaryModel boundaryModel (Subtype.val : ↥P.RF → P.SF.core.carrier) p)
    at hChain
  ext v
  obtain ⟨u,hu⟩ := hSurj p v
  have hv := congrArg (fun L : Plane →L[ℝ] ℝ => L u) (hNativeZero p)
  change A p (mfderiv boundaryModel 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4)
    (fun q : ↥P.RF => P.iF q.val) p u) = 0 at hv
  rw [hChain] at hv
  change A p (mfderiv boundaryModel 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4)
    P.iF p.val v) = 0
  have huRF :
      mfderiv boundaryModel boundaryModel
        (Subtype.val : ↥P.RF → P.SF.core.carrier) p u = v := hu
  change A p
    (mfderiv boundaryModel 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) P.iF p.val
      (mfderiv boundaryModel boundaryModel
        (Subtype.val : ↥P.RF → P.SF.core.carrier) p u)) = 0 at hv
  rw [huRF] at hv
  exact hv


/-- The original ONE-factory separated packet contract with every old field
retained and only the actual negative-velocity derivative/nonzero conclusion
appended. The native retained atlas is used only to consume actual physical
secants; no chosen-Sigma tangent identity is an assumption. -/
theorem ball_safe_packet_actual_original_rf_raw_transversality :
  ∀ (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w),
    ∃ cSigma : ChartedSpace Plane P.Sigma,
      letI : ChartedSpace Plane P.Sigma := cSigma
      ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
        letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
        ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ P.iSigma ∧
        (∀ p : P.Sigma, Function.Injective
          (mfderiv (𝓡 2) 𝓘(ℝ,E4) P.iSigma p)) ∧
        ∃ (nu : P.Sigma → E4) (J : P.Sigma → (E4 →L[ℝ] E4))
          (PsiReg : C(ULift.{u} {x : E4 // x ∉ P.K}, Circle)),
          Continuous J ∧
          ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ nu ∧
          (∀ p : P.Sigma,
            nu p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nu p‖ = 1) ∧
          (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 →
            ⟪P.iSigma p,nu p⟫_ℝ < 0) ∧
          ∃ hClosedK : IsClosed P.K,
            let O : TopologicalSpace.Opens E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
            ContMDiff 𝓘(ℝ,E4) (𝓡 1) ∞
              (fun x : O => PsiReg (ULift.up x)) ∧
            (∀ x : O,
              1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
            let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
              PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
            let W : Type u := ULift.{u} ↥S
            let incl : W → E4 := fun z => z.down.val
            ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
              letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
              ∃ hMW : IsManifold (𝓡∂ 3) ∞ W,
                letI : IsManifold (𝓡∂ 3) ∞ W := hMW
                ∃ (C0 : Set W) (hC0 : IsClopen C0),
                  let W0 : Type u := ↥C0
                  let incl0 : W0 → E4 := fun z => incl z.val
                  let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                      (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                  letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                  ∃ hM0 : IsManifold (𝓡∂ 3) ∞ W0,
                    letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                    CompactSpace W0 ∧ PathConnectedSpace W0 ∧
                    Topology.IsEmbedding incl0 ∧ (∀ z : W0, ‖incl0 z‖ ≤ 1) ∧
                    ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl0 ∧
                    (∀ z : W0, Function.Injective
                      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z)) ∧
                    ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                      {z : W0 | incl0 z ∈ P.K} ∧
                    ∃ bC : P.Sigma ≃ₜ
                        ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0),
                      (∀ p : P.Sigma, incl0 (bC p).val = P.iSigma p) ∧
                      ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (fun p : P.Sigma => (bC p).val) ∧
                    ∃ alpha0 : W0 → (E4 →L[ℝ] ℝ),
                      Continuous alpha0 ∧ (∀ z : W0, alpha0 z ≠ 0) ∧
                      (∀ z : W0, (alpha0 z).comp
                        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z) = 0) ∧
                      (∀ p : P.Sigma, alpha0 (bC p).val (nu p) = 0) ∧
                      (∀ p : P.Sigma, 0 < alpha0 (bC p).val (J p (nu p))) ∧
                      (∀ z : W0, ‖incl0 z‖ = 1 ↔ incl0 z ∈ P.iF '' P.RF) ∧
                      let n : W0 → E4 := fun z =>
                        (InnerProductSpace.toDual ℝ E4).symm (alpha0 z)
                      let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
                      let V : W0 → E4 := fun z => n z - a z • incl0 z
                      let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
                      let Wvec : W0 → E4 := fun z => kappa z • V z
                      let H : ℝ × W0 → E4 := fun q =>
                        (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
                          (incl0 q.2 + q.1 • Wvec q.2)
                      Continuous Wvec ∧ Continuous H ∧
                      (∀ z : W0, 0 < kappa z) ∧
                      (∀ z : W0, 0 < alpha0 z (Wvec z)) ∧
                      (∀ z : W0, H (0,z) = incl0 z) ∧
                      (∀ (t : ℝ) (z : W0), |t| ≤ 1 → ‖H (t,z)‖ ≤ 1) ∧
                      (∀ (t : ℝ) (z : W0), ‖incl0 z‖ = 1 → ‖H (t,z)‖ = 1) ∧
                      (∀ (t : ℝ) (z : W0), |t| ≤ 1 →
                        ‖incl0 z‖ < 1 → ‖H (t,z)‖ < 1) ∧
                      (∀ z : W0, HasDerivAt (fun t : ℝ => H (t,z)) (Wvec z) 0) ∧
                      ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
                        (∀ t : ℝ, 0 < |t| → |t| < eps →
                          Disjoint (Set.range (fun z : W0 => H (t,z)))
                            (Set.range incl0)) ∧
                        (∀ p : ↥P.RF,
                          HasDerivAt
                            (fun t : ℝ => OrientedSphereChart.ambientMap
                              (TargetSeifertPairing.rawNormalOffset m hm (-t) p.val))
                            (rawV P p.val) 0 ∧
                          alpha0 (bC (P.jF (ULift.up p))).val (rawV P p.val) ≠ 0) := by
  classical
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,
    hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    eps,heps,hepsOne,hSeparate⟩ :=
      ball_safe_packet_actual_original_w0_separated_ball_family e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
    PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
  let W : Type u := ULift.{u} ↥S
  let incl : W → E4 := fun z => z.down.val
  letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
  letI : IsManifold (𝓡∂ 3) ∞ W := hMW
  let W0 : Type u := ↥C0
  let incl0 : W0 → E4 := fun z => incl z.val
  let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
      (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
  letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
  letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
  letI : CompactSpace W0 := hCompact
  let zRF : ↥P.RF → W0 := fun p => (bC (P.jF (ULift.up p))).val
  have hzRF (p : ↥P.RF) : incl0 (zRF p) = P.iF p.val :=
    hPhysical (P.jF (ULift.up p))
  have hActualSecant := compact_transverse_secant incl0 hSmooth hEmbedding hRank
    alpha hAlphaCont hAlphaAnn
  have hRFSecant : ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ p q : ↥P.RF, ‖P.iF q.val - P.iF p.val‖ < delta →
        |alpha (zRF p) (P.iF q.val - P.iF p.val)| ≤
          eta * ‖P.iF q.val - P.iF p.val‖ := by
    intro eta heta
    obtain ⟨delta,hdelta,hbound⟩ := hActualSecant eta heta
    refine ⟨delta,hdelta,?_⟩
    intro p q hpq
    have hdist : ‖incl0 (zRF q) - incl0 (zRF p)‖ < delta := by
      simpa only [hzRF] using hpq
    simpa only [hzRF] using hbound (zRF p) (zRF q) hdist
  obtain ⟨haF,haFeps,haS,haSeps,hjF⟩ := packet_cut_and_inclusion m hm h2 w P
  have hPhysicalAnn := actual_rf_secant_annihilates_original_physical_derivative
    m hm h2 w P haF haFeps (fun p : ↥P.RF => alpha (zRF p)) hRFSecant
  refine ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,?_⟩
  intro nOut aOut VOut kappaOut WOut HOut
  refine ⟨hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    eps,heps,hepsOne,hSeparate,?_⟩
  intro p
  refine ⟨negative_offset_hasDerivAt P p.val,?_⟩
  have hpSphere : ‖P.iSigma (P.jF (ULift.up p))‖ = 1 := by
    change ‖(P.FF.embedding p.val : E4)‖ = 1
    exact _root_.mem_sphere_zero_iff_norm.mp (P.FF.embedding p.val).property
  exact actual_raw_nonzero_from_annihilation P p.val
    (alpha (zRF p)) (hAlphaNZ (zRF p)) (nu (P.jF (ULift.up p)))
    (hAlphaNu (P.jF (ULift.up p)))
    (hNuContact (P.jF (ULift.up p)) hpSphere) (hPhysicalAnn p)

end KnotHolonomy.ProofExecution20261021.Task0304OriginalRFRawTransversality