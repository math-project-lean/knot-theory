import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
import KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic
import KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualGradientHessianAndCriticality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open Filter Set
open scoped Topology ContDiff

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth

universe u v

section CompactFieldCalculus

variable {T : Type v} [TopologicalSpace T] [CompactSpace T]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Postcomposition with all values on the same compact carrier. -/
def compactPostcomposeMap (f : E → F) (hf : Continuous f) (x : C(T,E)) : C(T,F) :=
  ⟨fun z => f (x z), hf.comp x.continuous⟩

@[simp] theorem compactPostcomposeMap_apply (f : E → F) (hf : Continuous f)
    (x : C(T,E)) (z : T) :
    compactPostcomposeMap f hf x z = f (x z) := rfl

private def compactApplyLinear (d : C(T,E →L[ℝ] F)) : C(T,E) →ₗ[ℝ] C(T,F) where
  toFun h := ⟨fun z => d z (h z), d.continuous.clm_apply h.continuous⟩
  map_add' h k := by
    ext z
    change d z (h z + k z) = d z (h z) + d z (k z)
    exact (d z).map_add _ _
  map_smul' c h := by
    ext z
    change d z (c • h z) = c • d z (h z)
    exact (d z).map_smul _ _

private theorem compactApplyLinear_bound (d : C(T,E →L[ℝ] F)) (h : C(T,E)) :
    ‖compactApplyLinear d h‖ ≤ ‖d‖ * ‖h‖ := by
  apply (ContinuousMap.norm_le (compactApplyLinear d h) (mul_nonneg (norm_nonneg d) (norm_nonneg h))).2
  intro z
  change ‖d z (h z)‖ ≤ ‖d‖ * ‖h‖
  exact ((d z).le_opNorm (h z)).trans
    (mul_le_mul (d.norm_coe_le_norm z) (h.norm_coe_le_norm z)
      (norm_nonneg (h z)) (norm_nonneg d))

private def compactPointwiseApply (d : C(T,E →L[ℝ] F)) : C(T,E) →L[ℝ] C(T,F) :=
  (compactApplyLinear d).mkContinuous ‖d‖ (compactApplyLinear_bound d)

private theorem compactPointwiseApply_norm (d : C(T,E →L[ℝ] F)) :
    ‖compactPointwiseApply d‖ ≤ ‖d‖ :=
  (compactPointwiseApply d).opNorm_le_bound (norm_nonneg d) (compactApplyLinear_bound d)

private def compactPointwiseApplyLinear :
    C(T,E →L[ℝ] F) →ₗ[ℝ] (C(T,E) →L[ℝ] C(T,F)) where
  toFun := compactPointwiseApply
  map_add' d e := by
    apply ContinuousLinearMap.ext
    intro h
    ext z
    change (d z + e z) (h z) = d z (h z) + e z (h z)
    rfl
  map_smul' c d := by
    apply ContinuousLinearMap.ext
    intro h
    ext z
    change (c • d z) (h z) = c • d z (h z)
    rfl

/-- Both the base field and the applied linear map are measured in their
sup/operator norms. No norm continuity of the family of point evaluations
is used. -/
def compactPointwiseApplyCLM :
    C(T,E →L[ℝ] F) →L[ℝ] (C(T,E) →L[ℝ] C(T,F)) :=
  (compactPointwiseApplyLinear (T := T) (E := E) (F := F)).mkContinuous 1
    (fun (d : C(T,E →L[ℝ] F)) => by
      change ‖compactPointwiseApply d‖ ≤ 1 * ‖d‖
      simpa only [one_mul] using compactPointwiseApply_norm d)

@[simp] theorem compactPointwiseApplyCLM_apply (d : C(T,E →L[ℝ] F))
    (h : C(T,E)) (z : T) :
    compactPointwiseApplyCLM d h z = d z (h z) := rfl

private theorem compactPostcompose_hasFDerivAt [ProperSpace E]
    (f : E → F) (hf : ContDiff ℝ ∞ f) (x : C(T,E)) :
    HasFDerivAt (compactPostcomposeMap f hf.continuous)
      (compactPointwiseApplyCLM
        (compactPostcomposeMap (fderiv ℝ f)
          (contDiff_infty_iff_fderiv.mp hf).2.continuous x)) x := by
  have hDiff : Differentiable ℝ f := (contDiff_infty_iff_fderiv.mp hf).1
  have hDc : Continuous (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2.continuous
  let outer : Set E := Metric.closedBall (0 : E) (‖x‖ + 1)
  have hOuter : IsCompact outer := isCompact_closedBall _ _
  have hUni : UniformContinuousOn (fderiv ℝ f) outer :=
    hOuter.uniformContinuousOn_of_continuous hDc.continuousOn
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hUniform⟩ := Metric.uniformContinuousOn_iff_le.mp hUni ε hε
  let η : ℝ := min 1 δ
  have hη : 0 < η := lt_min zero_lt_one hδ
  have hSmall : ∀ᶠ h : C(T,E) in 𝓝 0, ‖h‖ < η :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hη)
  filter_upwards [hSmall] with h hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro z
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, compactPostcomposeMap_apply,
    compactPointwiseApplyCLM_apply]
  let inner : Set E := Metric.closedBall (x z) η
  have hz : x z ∈ outer := by
    have hn : ‖x z‖ ≤ ‖x‖ + 1 := (x.norm_coe_le_norm z).trans (le_add_of_nonneg_right zero_le_one)
    simpa only [outer,Metric.mem_closedBall,dist_zero_right] using hn
  have hx : x z ∈ inner := by
    simpa only [inner,Metric.mem_closedBall,dist_self] using hη.le
  have hy : x z + h z ∈ inner := by
    have hn : ‖h z‖ ≤ η := (h.norm_coe_le_norm z).trans hh.le
    simpa only [inner,Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left] using hn
  have hBound (w : E) (hw : w ∈ inner) : ‖fderiv ℝ f w - fderiv ℝ f (x z)‖ ≤ ε := by
    have hDist : dist w (x z) ≤ η := hw
    have hMem : w ∈ outer := by
      have h1 : ‖w - x z‖ ≤ 1 :=
        (by simpa only [dist_eq_norm] using hDist : ‖w - x z‖ ≤ η).trans
          (min_le_left _ _)
      have h2 : ‖w‖ ≤ ‖x‖ + 1 := calc
        ‖w‖ = ‖(w - x z) + x z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - x z‖ + ‖x z‖ := norm_add_le _ _
        _ ≤ 1 + ‖x‖ := add_le_add h1 (x.norm_coe_le_norm z)
        _ = ‖x‖ + 1 := add_comm _ _
      simpa only [outer,Metric.mem_closedBall,dist_zero_right] using h2
    simpa only [dist_eq_norm] using
      hUniform w hMem (x z) hz (hDist.trans (min_le_right _ _))
  have hTaylor :=
    Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (φ := fderiv ℝ f (x z))
      (fun w _ => hDiff w) hBound (convex_closedBall _ _) hx hy
  simp only [add_sub_cancel_left] at hTaylor
  exact hTaylor.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm z) hε.le)

private theorem compactPostcompose_contDiff_nat [ProperSpace E] (n : ℕ) :
    ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : E → G) (hf : ContDiff ℝ ∞ f),
      ContDiff ℝ (n : ℕ) (compactPostcomposeMap (T := T) f hf.continuous) := by
  induction n with
  | zero =>
    intro G _ _ f hf
    have h : Differentiable ℝ (compactPostcomposeMap (T := T) f hf.continuous) :=
      fun x => (compactPostcompose_hasFDerivAt f hf x).differentiableAt
    simpa only [Nat.cast_zero,contDiff_zero] using h.continuous
  | succ n ih =>
    intro G _ _ f hf
    have hfd := (contDiff_infty_iff_fderiv.mp hf).2
    let L : C(T,E →L[ℝ] G) →L[ℝ] (C(T,E) →L[ℝ] C(T,G)) := compactPointwiseApplyCLM
    have hD : Differentiable ℝ (compactPostcomposeMap (T := T) f hf.continuous) :=
      fun x => (compactPostcompose_hasFDerivAt f hf x).differentiableAt
    have heq :
        fderiv ℝ (compactPostcomposeMap (T := T) f hf.continuous) =
          L ∘ compactPostcomposeMap (T := T) (fderiv ℝ f) hfd.continuous := by
      funext x
      exact (compactPostcompose_hasFDerivAt f hf x).fderiv
    have hC : ContDiff ℝ (n : ℕ) (fderiv ℝ (compactPostcomposeMap (T := T) f hf.continuous)) := by
      rw [heq]
      exact (L.contDiff).comp (ih (E →L[ℝ] G) (fderiv ℝ f) hfd)
    have h : ContDiff ℝ ((n : ℕ∞ω) + 1) (compactPostcomposeMap (T := T) f hf.continuous) :=
      contDiff_succ_iff_fderiv.mpr ⟨hD, by simp, hC⟩
    simpa only [Nat.cast_succ] using h

theorem the_actual_compact_field_postcomposition_is_banach_smooth [ProperSpace E]
    (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (compactPostcomposeMap (T := T) f hf.continuous) ∧
    (∀ (x h : C(T,E)) (z : T),
      fderiv ℝ (compactPostcomposeMap (T := T) f hf.continuous) x h z =
        fderiv ℝ f (x z) (h z)) := by
  refine ⟨contDiff_infty.mpr (fun n => compactPostcompose_contDiff_nat n F f hf), ?_⟩
  intro x h z
  rw [(compactPostcompose_hasFDerivAt f hf x).fderiv]
  simp only [compactPointwiseApplyCLM_apply, compactPostcomposeMap_apply]

end CompactFieldCalculus

example : ∀ {T E F : Type} [TopologicalSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace E]
    (f : E → F) (hf : ContDiff ℝ ∞ f),
    ContDiff ℝ ∞ (compactPostcomposeMap (T := T) f hf.continuous) ∧
    (∀ (x h : C(T,E)) (z : T),
      fderiv ℝ (compactPostcomposeMap (T := T) f hf.continuous) x h z =
        fderiv ℝ f (x z) (h z)) :=
  by
    intro T E F _ _ _ _ _ _ _ f hf
    exact the_actual_compact_field_postcomposition_is_banach_smooth (T := T) f hf
#print axioms compactPointwiseApplyCLM_apply
#print axioms the_actual_compact_field_postcomposition_is_banach_smooth

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth

noncomputable section
open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise Manifold unitInterval ContDiff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDiskTransportHasItsActualBanachSmoothness
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private actualDiskZeroTrace actualSignedDiskRow_integrable actualSignedDiskRow_bound
  actualAtomDiskSlice_continuous_after_fixed_path from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth

section NativeAtom

private theorem actualClosedAtomDisk_compact : CompactSpace ClosedAtomDisk := by
  change CompactSpace {z : ℂ // ‖z‖ ≤ 1}
  have he : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  exact isCompact_iff_compactSpace.mp
    (Eq.mpr (congrArg (fun s : Set ℂ => IsCompact s) he) (isCompact_closedBall (0 : ℂ) 1))

attribute [local instance] actualClosedAtomDisk_compact

private def originalSignedDiskIntLinear (rho : ClosedAtomDisk → ℝ) (hρ : Continuous rho) :
    C(ClosedAtomDisk, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ z : ℂ, actualSignedDiskRow rho f z
  map_add' f g := by
    have he :
        actualSignedDiskRow rho (f + g) =
          actualSignedDiskRow rho f + actualSignedDiskRow rho g := by
      funext z
      by_cases hz : ‖z‖ ≤ 1 <;>
        simp [actualSignedDiskRow, actualDiskZeroTrace, hz, mul_add]
    change (∫ z : ℂ, actualSignedDiskRow rho ((f : ClosedAtomDisk → ℝ) + (g : ClosedAtomDisk → ℝ)) z) = _
    rw [he]
    change (∫ z : ℂ, actualSignedDiskRow rho f z + actualSignedDiskRow rho g z) = _
    exact integral_add
      (actualSignedDiskRow_integrable rho f hρ f.continuous)
      (actualSignedDiskRow_integrable rho g hρ g.continuous)
  map_smul' c f := by
    have he : actualSignedDiskRow rho (c • f) =
        fun z => c * actualSignedDiskRow rho f z := by
      funext z
      by_cases hz : ‖z‖ ≤ 1 <;>
        simp [actualSignedDiskRow, actualDiskZeroTrace, hz, smul_eq_mul, mul_left_comm]
    change (∫ z : ℂ, actualSignedDiskRow rho (c • (f : ClosedAtomDisk → ℝ)) z) = _
    rw [he, integral_const_mul] <;> rfl

/-- The original signed density and original zero trace outside the entire
closed disk, as a continuous linear functional in the actual uniform norm. -/
def originalSignedDiskIntegralCLM (rho : ClosedAtomDisk → ℝ) (hρ : Continuous rho) :
    C(ClosedAtomDisk, ℝ) →L[ℝ] ℝ :=
  (originalSignedDiskIntLinear rho hρ).mkContinuous
    (∫ z : ℂ, actualDiskZeroTrace (fun a => |rho a|) z) fun f => by
    have hb : ∀ z, |f z| ≤ ‖f‖ := fun z => by
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z
    exact (actualSignedDiskRow_bound rho f hρ hb).trans_eq (mul_comm _ _)

@[simp] theorem originalSignedDiskIntegralCLM_apply (rho : ClosedAtomDisk → ℝ)
    (hρ : Continuous rho) (f : C(ClosedAtomDisk, ℝ)) :
    originalSignedDiskIntegralCLM rho hρ f = ∫ z : ℂ, actualSignedDiskRow rho f z := rfl

/-- One smooth atom on the exact native Banach model, with the original
coefficient map, ambient class, physical signed derivative and core value. -/
structure ActualNativeBanachSmoothSignedAtom (K : Representative) (n ell : ℕ)
    (hn : 0 < (n : ℝ)) (R : SmoothConnection K) (k : ℕ) (g : IntrinsicGenerator K) where
  L : Fin g.arity → BanachConfiguration K n ell hn.ne' R k →L[ℝ] C(ClosedAtomDisk × I, Matrix2)
  suPath : ∀ (u : BanachConfiguration K n ell hn.ne' R k) j z t,
    actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2
  ambient : AmbientClassFunction g.arity
  derivative : BanachConfiguration K n ell hn.ne' R k →
    BanachConfiguration K n ell hn.ne' R k →L[ℝ] ℝ
  class_read : ∀ X : Fin g.arity → SU2,
    ambient.scalar (fun j => (X j : Matrix2)) = g.class_function.scalar X
  smooth : ContDiff ℝ ∞ (actualCompletedIntrinsicValue K n ell hn R k g L suPath ambient)
  core_read : ∀ a : Core K n ell hn.ne' R k,
    actualCompletedIntrinsicValue K n ell hn R k g L suPath ambient (coreToBanach K n ell hn.ne' R k a) =
      intrinsicValue g (coreConnection R a.val)
  derivative_realizes : ∀ u,
    HasFDerivAt (actualCompletedIntrinsicValue K n ell hn R k g L suPath ambient) (derivative u) u
  derivative_signed_read : ∀ u v, derivative u v = ∫ z : ℂ,
    actualSignedDiskRow (fun a => g.disk_density.density a.val)
      (fun a => actualCompletedIntrinsicDerivativeRow K n ell hn R k g L suPath ambient u a v) z

namespace ActualNativeBanachSmoothSignedAtom

abbrev value {K : Representative} {n ell k : ℕ} {hn : 0 < (n : ℝ)}
    {R : SmoothConnection K} {g : IntrinsicGenerator K}
    (H : ActualNativeBanachSmoothSignedAtom K n ell hn R k g) :
    BanachConfiguration K n ell hn.ne' R k → ℝ :=
  actualCompletedIntrinsicValue K n ell hn R k g H.L H.suPath H.ambient

end ActualNativeBanachSmoothSignedAtom

set_option maxHeartbeats 9000000 in
theorem the_same_original_signed_disk_atom_has_its_actual_Banach_smooth_scalar
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (hk : 3 ≤ k) (g : IntrinsicGenerator K) :
    Nonempty (ActualNativeBanachSmoothSignedAtom K n ell hn R k g) := by
  let U := BanachConfiguration K n ell hn.ne' R k
  obtain ⟨L,hSu,F,D,M,hM,hCoreCoeff,hTan,hClass,hCore,hD,hSigned,hR⟩ :=
    the_original_completed_signed_disk_atom_has_its_actual_unweighted_derivative K n ell hn R k hk g
  obtain ⟨hBase,hRho,_⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths K g
  have hBc (u : U) (i : Fin g.arity) :
      Continuous (actualCompletedDiskCoefficient n ell hn R k g L u i) :=
    (hBase R i).add (actualAtomDiskSlice_continuous_after_fixed_path (L i u))
  let E : U → C(ClosedAtomDisk, Fin g.arity → Matrix2) :=
    nativeCompletedEndpointField K n ell hn R k g L hSu hBc
  have hEs : ContDiff ℝ ∞ E :=
    nativeCompletedEndpointField_contDiff K n ell hn R k g L hSu hBc
  let J : C(ClosedAtomDisk, Fin g.arity → Matrix2) → C(ClosedAtomDisk, ℝ) :=
    compactPostcomposeMap F.scalar F.smooth.continuous
  letI : ProperSpace (Fin g.arity → Matrix2) := FiniteDimensional.proper ℝ _
  have hJs : ContDiff ℝ ∞ J :=
    (the_actual_compact_field_postcomposition_is_banach_smooth
      (T := ClosedAtomDisk) F.scalar F.smooth).1
  let Q := originalSignedDiskIntegralCLM (fun a => g.disk_density.density a.val) hRho
  have hS : ContDiff ℝ ∞ (Q ∘ J ∘ E) := Q.contDiff.comp (hJs.comp hEs)
  have he : actualCompletedIntrinsicValue K n ell hn R k g L hSu F = Q ∘ J ∘ E := by
    funext u
    have hPoint (z : ClosedAtomDisk) : E u z =
        fun j => (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z j : Matrix2) := by
      funext j
      exact nativeCompletedEndpointField_apply K n ell hn R k g L hSu hBc u z j
    have hF : ((J (E u)) : ClosedAtomDisk → ℝ) =
        fun z => F.scalar (fun j => (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z j : Matrix2)) := by
      funext z
      change F.scalar (E u z) = _
      rw [hPoint z]
    change actualCompletedIntrinsicValue K n ell hn R k g L hSu F u = Q (J (E u))
    simp only [Q, originalSignedDiskIntegralCLM_apply, actualCompletedIntrinsicValue, hF]
  have hSmooth : ContDiff ℝ ∞ (actualCompletedIntrinsicValue K n ell hn R k g L hSu F) := by
    rw [he]
    exact hS
  exact ⟨⟨L,hSu,F,D,hClass,hSmooth,hCore,hD,hSigned⟩⟩

end NativeAtom

example : ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ), 3 ≤ k → ∀ g : IntrinsicGenerator K,
    Nonempty (ActualNativeBanachSmoothSignedAtom K n ell hn R k g) := the_same_original_signed_disk_atom_has_its_actual_Banach_smooth_scalar
#print axioms originalSignedDiskIntegralCLM_apply
#print axioms the_same_original_signed_disk_atom_has_its_actual_Banach_smooth_scalar

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open scoped BigOperators ENNReal ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel

open private actual_complete_core_has_dense_exact_image from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth

section RepeatedFiniteCatalogue

variable {K : Representative} {m : ℕ}

/-- An exact original WeightedFamily, with finitely many genuine atoms
repeated by any tag. This construction demands neither cylinder density
nor the unrestricted ambient analytic series property. -/
def actualRepeatedFiniteWeightedFamily (g : Fin m → IntrinsicGenerator K)
    (tag : ℕ → Fin m) : WeightedFamily K where
  generator i := g (tag i)
  weight _ := 1
  weight_pos _ := zero_lt_one

def actualTagCoefficient (tag : ℕ → Fin m) (p : Perturbation) (j : Fin m) : ℝ :=
  ∑' i : ℕ, if tag i = j then p i else 0

private theorem actualTagCoefficient_summable (tag : ℕ → Fin m) (p : Perturbation) (j : Fin m) :
    Summable (fun i : ℕ => if tag i = j then p i else 0) := by
  have hs : HasSum (fun i : ℕ => ‖p i‖) ‖p‖ := by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using
      lp.hasSum_norm (p := (1 : ENNReal)) (by simp) p
  exact Summable.of_norm_bounded hs.summable fun i => by
    by_cases he : tag i = j
    · simp [he]
    · simp [he]

/-- The original infinite series, not a replacement definition, actually
regroups into the finite tag sum because the signed coefficients are l1. -/
theorem the_actual_repeated_native_series_has_its_finite_tag_sum
    (g : Fin m → IntrinsicGenerator K) (tag : ℕ → Fin m) (p : Perturbation)
    (A : SmoothConnection K) :
    HasSum (seriesTerm (actualRepeatedFiniteWeightedFamily g tag) p A)
      (∑ j : Fin m, actualTagCoefficient tag p j * intrinsicValue (g j) A) := by
  classical
  let d : Fin m → ℕ → ℝ := fun j i => if tag i = j then p i else 0
  let f : Fin m → ℝ := fun j => intrinsicValue (g j) A
  have hin (i : ℕ) : seriesTerm (actualRepeatedFiniteWeightedFamily g tag) p A i =
      ∑ j : Fin m, d j i * f j := by
    change (p i / 1) * f (tag i) = _
    rw [div_one, Finset.sum_eq_single (tag i)]
    · simp [d]
    · intro j _ hne
      simp [d, Ne.symm hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  change HasSum (seriesTerm (actualRepeatedFiniteWeightedFamily g tag) p A)
    (∑ j : Fin m, actualTagCoefficient tag p j * f j)
  rw [show seriesTerm (actualRepeatedFiniteWeightedFamily g tag) p A =
    (fun i : ℕ => ∑ j : Fin m, d j i * f j) from funext hin]
  exact hasSum_sum (s := Finset.univ) (fun j _ =>
    (actualTagCoefficient_summable tag p j).hasSum.mul_right (f j))

theorem the_actual_repeated_native_series_is_its_finite_tag_sum
    (g : Fin m → IntrinsicGenerator K) (tag : ℕ → Fin m) (p : Perturbation)
    (A : SmoothConnection K) :
    seriesValue (actualRepeatedFiniteWeightedFamily g tag) p A =
      ∑ j : Fin m, actualTagCoefficient tag p j * intrinsicValue (g j) A := by
  exact (the_actual_repeated_native_series_has_its_finite_tag_sum g tag p A).tsum_eq

variable {n ell k : ℕ} {hn : 0 < (n : ℝ)} {R : SmoothConnection K}
  {g : Fin m → IntrinsicGenerator K}

def actualRepeatedFiniteScalar
    (H : ∀ j, ActualNativeBanachSmoothSignedAtom K n ell hn R k (g j))
    (tag : ℕ → Fin m) (p : Perturbation) (u : BanachConfiguration K n ell hn.ne' R k) : ℝ :=
  ∑ j : Fin m, actualTagCoefficient tag p j * (H j).value u

def actualRepeatedFiniteDerivative
    (H : ∀ j, ActualNativeBanachSmoothSignedAtom K n ell hn R k (g j))
    (tag : ℕ → Fin m) (p : Perturbation) (u : BanachConfiguration K n ell hn.ne' R k) :
    BanachConfiguration K n ell hn.ne' R k →L[ℝ] ℝ :=
  ∑ j : Fin m, actualTagCoefficient tag p j • (H j).derivative u

theorem actualRepeatedFiniteScalar_contDiff
    (H : ∀ j, ActualNativeBanachSmoothSignedAtom K n ell hn R k (g j))
    (tag : ℕ → Fin m) (p : Perturbation) :
    ContDiff ℝ ∞ (actualRepeatedFiniteScalar H tag p) := by
  apply ContDiff.sum
  intro j hj
  simpa only [smul_eq_mul] using (ContDiff.const_smul (actualTagCoefficient tag p j) (H j).smooth)

theorem actualRepeatedFiniteScalar_hasDerivative
    (H : ∀ j, ActualNativeBanachSmoothSignedAtom K n ell hn R k (g j))
    (tag : ℕ → Fin m) (p : Perturbation) (u : BanachConfiguration K n ell hn.ne' R k) :
    HasFDerivAt (actualRepeatedFiniteScalar H tag p) (actualRepeatedFiniteDerivative H tag p u) u := by
  apply HasFDerivAt.fun_sum
  intro j hj
  exact ((H j).derivative_realizes u).const_mul (actualTagCoefficient tag p j)

theorem actualRepeatedFiniteScalar_core
    (H : ∀ j, ActualNativeBanachSmoothSignedAtom K n ell hn R k (g j))
    (tag : ℕ → Fin m) (p : Perturbation) (a : Core K n ell hn.ne' R k) :
    actualRepeatedFiniteScalar H tag p (coreToBanach K n ell hn.ne' R k a) =
      coreValue K n ell hn.ne' R k (actualRepeatedFiniteWeightedFamily g tag) p a := by
  change (∑ j : Fin m, actualTagCoefficient tag p j *
      (H j).value (coreToBanach K n ell hn.ne' R k a)) =
    seriesValue (actualRepeatedFiniteWeightedFamily g tag) p (coreConnection R a.val)
  rw [the_actual_repeated_native_series_is_its_finite_tag_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun x : ℝ => actualTagCoefficient tag p j * x) ((H j).core_read a)

/-- This is the actual original globally quantified continuous-extension
proof on the whole l1 coefficient space, earned by finite regrouping and
the exact dense native jet core. No analytic/density family premise. -/
theorem actualRepeatedFiniteCatalogue_hasNativeExtension
    (H : ∀ j, ActualNativeBanachSmoothSignedAtom K n ell hn R k (g j))
    (tag : ℕ → Fin m) :
    BanachPerturbationExtensionGoal K n ell hn.ne' R k (actualRepeatedFiniteWeightedFamily g tag) := by
  intro p
  let F := actualRepeatedFiniteScalar H tag p
  have hC : Continuous F := (actualRepeatedFiniteScalar_contDiff H tag p).continuous
  refine ⟨F, ⟨hC, actualRepeatedFiniteScalar_core H tag p⟩, ?_⟩
  intro F' hF'
  apply (actual_complete_core_has_dense_exact_image K n ell hn R k).equalizer hF'.1 hC
  funext a
  exact (hF'.2 a).trans (actualRepeatedFiniteScalar_core H tag p a).symm

/-- Direct read of the original Classical.choose evaluation, by original
uniqueness, for every signed coefficient vector and every actual point. -/
theorem actualRepeatedFiniteCatalogue_exactOriginalRead
    (H : ∀ j, ActualNativeBanachSmoothSignedAtom K n ell hn R k (g j))
    (tag : ℕ → Fin m) (p : Perturbation) :
    banachPerturbationValue K n ell hn.ne' R k (actualRepeatedFiniteWeightedFamily g tag)
      (actualRepeatedFiniteCatalogue_hasNativeExtension H tag) p =
    actualRepeatedFiniteScalar H tag p := by
  let hp := actualRepeatedFiniteCatalogue_hasNativeExtension H tag
  apply (hp p).unique (Classical.choose_spec (hp p).exists)
  exact ⟨(actualRepeatedFiniteScalar_contDiff H tag p).continuous, actualRepeatedFiniteScalar_core H tag p⟩

theorem the_actual_finite_catalogue_supplies_native_smooth_values_and_derivatives
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K) (k : ℕ)
    (hk : 3 ≤ k) (m : ℕ) (g : Fin m → IntrinsicGenerator K) (tag : ℕ → Fin m) :
    let U := BanachConfiguration K n ell hn.ne' R k
    let Q := actualRepeatedFiniteWeightedFamily g tag
    ∃ (H : ∀ j, ActualNativeBanachSmoothSignedAtom K n ell hn R k (g j))
      (hp : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q), ∀ p : Perturbation,
      banachPerturbationValue K n ell hn.ne' R k Q hp p = actualRepeatedFiniteScalar H tag p ∧
      ContDiff ℝ ∞ (banachPerturbationValue K n ell hn.ne' R k Q hp p) ∧
      ∀ u : U, HasFDerivAt (banachPerturbationValue K n ell hn.ne' R k Q hp p)
        (actualRepeatedFiniteDerivative H tag p u) u := by
  let H (j : Fin m) := Classical.choice
    (the_same_original_signed_disk_atom_has_its_actual_Banach_smooth_scalar K n ell hn R k hk (g j))
  refine ⟨H, actualRepeatedFiniteCatalogue_hasNativeExtension H tag, ?_⟩
  intro p
  have h := actualRepeatedFiniteCatalogue_exactOriginalRead H tag p
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    exact actualRepeatedFiniteScalar_contDiff H tag p
  · intro u
    rw [h]
    exact actualRepeatedFiniteScalar_hasDerivative H tag p u

end RepeatedFiniteCatalogue

example : ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K) (k : ℕ),
    3 ≤ k → ∀ (m : ℕ) (g : Fin m → IntrinsicGenerator K) (tag : ℕ → Fin m),
    let U := BanachConfiguration K n ell hn.ne' R k
    let Q := actualRepeatedFiniteWeightedFamily g tag
    ∃ (H : ∀ j, ActualNativeBanachSmoothSignedAtom K n ell hn R k (g j))
      (hp : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q), ∀ p : Perturbation,
      banachPerturbationValue K n ell hn.ne' R k Q hp p = actualRepeatedFiniteScalar H tag p ∧
      ContDiff ℝ ∞ (banachPerturbationValue K n ell hn.ne' R k Q hp p) ∧
      ∀ u : U, HasFDerivAt (banachPerturbationValue K n ell hn.ne' R k Q hp p)
        (actualRepeatedFiniteDerivative H tag p u) u := the_actual_finite_catalogue_supplies_native_smooth_values_and_derivatives
example : ∀ {K : Representative} {m : ℕ} (g : Fin m → IntrinsicGenerator K)
    (tag : ℕ → Fin m) (p : Perturbation) (A : SmoothConnection K),
    HasSum (seriesTerm (actualRepeatedFiniteWeightedFamily g tag) p A)
      (∑ j : Fin m, actualTagCoefficient tag p j * intrinsicValue (g j) A) := the_actual_repeated_native_series_has_its_finite_tag_sum
#print axioms the_actual_repeated_native_series_has_its_finite_tag_sum
#print axioms the_actual_repeated_native_series_is_its_finite_tag_sum
#print axioms the_actual_finite_catalogue_supplies_native_smooth_values_and_derivatives

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic
open KnotHolonomy.ProofExecution20261113.OriginalTargetChernSimonsHasItsActualGradientHessianAndCriticality

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth

theorem actualTargetRepeatedDegreePositive (s : TargetSetup) : 0 < (s.degree : ℝ) := by
  exact_mod_cast s.degree_pos

/-- Same original target, with an actual finite catalogue repeated in the
existing l1 carrier. The geometric evaluation uses the genuinely constructed
original extension and Chern–Simons proofs, not an admissible-family premise. -/
structure ActualTargetRepeatedFinitePerturbation (s : TargetSetup) (m : ℕ)
    (g : Fin m → IntrinsicGenerator s.x.representative) (tag : ℕ → Fin m) where
  atom : ∀ j, ActualNativeBanachSmoothSignedAtom s.x.representative s.degree s.exponent
    (actualTargetRepeatedDegreePositive s) (targetReference s.x) s.order (g j)
  banach : BanachPerturbationExtensionGoal s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order (actualRepeatedFiniteWeightedFamily g tag)
  chern_simons : ChernSimonsRealizationGoal s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order
  signed_value : ∀ p : Perturbation,
    banachPerturbationValue s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order (actualRepeatedFiniteWeightedFamily g tag) banach p =
      actualRepeatedFiniteScalar atom tag p
  functional_smooth : FunctionalSmoothnessGoal s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order (actualRepeatedFiniteWeightedFamily g tag) banach chern_simons
  actual_derivative : ∀ (p : Perturbation) (u : s.BanachSpace),
    HasFDerivAt (perturbedFunctional s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order (actualRepeatedFiniteWeightedFamily g tag) banach chern_simons p)
      (fderiv ℝ (chernSimonsValue s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order chern_simons) u +
      (2 : ℝ) • actualRepeatedFiniteDerivative atom tag p u) u
  actual_core : ∀ (p : Perturbation)
    (a : Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order),
    perturbedFunctional s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order (actualRepeatedFiniteWeightedFamily g tag) banach chern_simons p
      (coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order a) =
    coreChernSimons s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order a +
      2 * seriesValue (actualRepeatedFiniteWeightedFamily g tag) p
        (coreConnection (targetReference s.x) a.val)

set_option maxHeartbeats 10000000 in
theorem the_actual_target_finite_catalogue_has_its_genuine_smooth_perturbed_functional
    (s : TargetSetup) (m : ℕ) (g : Fin m → IntrinsicGenerator s.x.representative) (tag : ℕ → Fin m) :
    Nonempty (ActualTargetRepeatedFinitePerturbation s m g tag) := by
  let K := s.x.representative
  let A := targetReference s.x
  let U := s.BanachSpace
  let Q := actualRepeatedFiniteWeightedFamily g tag
  have hNativeCS := the_same_original_target_has_its_native_cs_frechet_hessian_and_actual_criticality
  unfold ExpectedWholeB2870 at hNativeCS
  obtain ⟨_,_,_,hc,_⟩ := hNativeCS s
  obtain ⟨H,hp,hP⟩ :=
    the_actual_finite_catalogue_supplies_native_smooth_values_and_derivatives K s.degree s.exponent
      (actualTargetRepeatedDegreePositive s) A s.order s.order_large m g tag
  let F := chernSimonsValue K s.degree s.exponent s.degree_ne_zero A s.order hc
  have hCS := the_original_realized_chern_simons_is_its_smooth_banach_cubic
    K s.degree s.exponent s.degree_ne_zero A s.order hc
  have hFs : ContDiff ℝ ∞ F := hCS.2.2.1
  have hFd (u : U) : HasFDerivAt F (fderiv ℝ F u) u := hCS.2.2.2 u
  refine ⟨⟨H,hp,hc,fun p => (hP p).1,?_,?_,?_⟩⟩
  · intro p
    change ContDiff ℝ ∞ (fun u : U => F u +
      2 * banachPerturbationValue K s.degree s.exponent s.degree_ne_zero A s.order Q hp p u)
    exact hFs.add (contDiff_const.mul (hP p).2.1)
  · intro p u
    change HasFDerivAt (fun w : U => F w +
      2 * banachPerturbationValue K s.degree s.exponent s.degree_ne_zero A s.order Q hp p w)
      (fderiv ℝ F u + (2 : ℝ) • actualRepeatedFiniteDerivative H tag p u) u
    exact (hFd u).add (((hP p).2.2 u).const_mul (2 : ℝ))
  · intro p a
    have hc0 : F (coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order a) =
        coreChernSimons K s.degree s.exponent s.degree_ne_zero A s.order a :=
      (Classical.choose_spec hc.2.exists).2 a
    change F (coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order a) +
      2 * banachPerturbationValue K s.degree s.exponent s.degree_ne_zero A s.order Q hp p
        (coreToBanach K s.degree s.exponent s.degree_ne_zero A s.order a) = _
    rw [hc0, banachPerturbationValue_core] <;> rfl

example : ∀ (s : TargetSetup) (m : ℕ) (g : Fin m → IntrinsicGenerator s.x.representative)
    (tag : ℕ → Fin m), Nonempty (ActualTargetRepeatedFinitePerturbation s m g tag) :=
  the_actual_target_finite_catalogue_has_its_genuine_smooth_perturbed_functional
#print axioms the_actual_target_finite_catalogue_has_its_genuine_smooth_perturbed_functional

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
