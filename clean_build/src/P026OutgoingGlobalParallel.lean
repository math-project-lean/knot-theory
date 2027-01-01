import P026OutgoingGlobalOperator

/-! Exact original GG24 metric-dual parallelism, tested against the actual
same global frame, gives the full original global coefficient equation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingGlobal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG20 GG22 GG24 GG26CanonicalFibre P026Ordinary GG28Construction
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)
include hPositive D20

/-- Test the inherited physical equation against the actual original
constant global-frame columns; no new parallelism hypothesis appears. -/
theorem curve_parallel (e : ℝ → ActualPulledEndCover x d S) (t : ℝ)
    (he : ContinuousAt e t) (ht : 1 < actualAttachedTime d.disk (point x d S (e t)).val)
    (A : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun s => point x d S (e s)) t →
    deriv (fun s => isometry x d S hS hAb anchor (e s) A) t +
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (point x d S (e t))
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (fun s => point x d S (e s)) t 1)
        (isometry x d S hS hAb anchor (e t) A) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP
  let G := fun s => isometry x d S hS hAb anchor (e s) A
  let C := actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (point x d S (e t))
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (fun s => point x d S (e s)) t 1)
  have hG := (column_smoothAt x d S hS hAb anchor hPositive D20 e t he A hP).differentiableAt (by simp)
  have htest (T : AdjointModel) : inner ℝ (deriv G t) T = inner ℝ (G t) (C T) := by
    let Tsec := originalFrameSection S.bundle (actualAmbientSection S.bundle) (actualAmbientSection_smooth S.bundle) T
    have hT : SmoothSection S.bundle S.adjoint Tsec := actualOriginalFrame_smooth S.bundle S.adjoint T
    have hp := actualCanonicalPhysicalFrame_local_metric_parallel x d S hS hAb hPositive anchor D20
      e (initialFrame S hS hAb anchor A) Tsec hT t he ht hP
    have hf : (fun s => inner ℝ (G s) T) =
        (fun s => inner ℝ (actualCanonicalPhysicalFrame x d S hS hAb anchor (e s)
          (initialFrame S hS hAb anchor A)) (Tsec (point x d S (e s)))) :=
      funext (fun s => pair_read x d S hS hAb anchor (e s) A T)
    have hv : inner ℝ (actualCanonicalPhysicalFrame x d S hS hAb anchor (e t)
          (initialFrame S hS hAb anchor A))
        (S.nativeAdjoint.val Tsec (point x d S (e t))
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (fun s => point x d S (e s)) t 1)) =
        inner ℝ (G t) (C T) := by
      have hh := (actualOriginalFrame S.bundle (point x d S (e t))).inner_map_map (G t) (C T)
      change inner ℝ (actualOriginalFrame S.bundle (point x d S (e t))
        (isometry x d S hS hAb anchor (e t) A))
        (actualOriginalFrame S.bundle (point x d S (e t))
          (actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint _ _ T)) = _ at hh
      rw [physical_read, actualOriginalCoefficients_read, LinearIsometryEquiv.apply_symm_apply] at hh
      exact hh
    change HasDerivAt (fun s => inner ℝ (actualCanonicalPhysicalFrame x d S hS hAb anchor (e s)
      (initialFrame S hS hAb anchor A)) (Tsec (point x d S (e s)))) _ t at hp
    rw [← hf] at hp
    have hd : HasDerivAt (fun s => inner ℝ (G s) T) (inner ℝ (deriv G t) T) t := by
      simpa only [G, inner_zero_right, inner_zero_left, zero_add, add_zero] using hG.hasDerivAt.inner ℝ (hasDerivAt_const t T)
    exact (hd.unique hp).trans hv
  have hskew (T R : AdjointModel) : inner ℝ (C T) R + inner ℝ T (C R) = 0 :=
    originalFrameConnection_skew S.bundle (actualAmbientSection S.bundle) (actualAmbientSection_smooth S.bundle)
      S.adjoint S.reference S.nativeAdjoint (actualOriginalPoint S.bundle (point x d S (e t))) _ T R
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change inner ℝ (deriv G t + C (G t)) (deriv G t + C (G t)) = 0
  rw [inner_add_left, htest]
  exact (add_comm _ _).trans (hskew (G t) (deriv G t + C (G t)))

section Parameter
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem parallel_along (e : P → ActualPulledEndCover x d S) (z : P)
    (he : ContinuousAt e z) (ht : 1 < actualAttachedTime d.disk (point x d S (e z)).val)
    (A : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,P) (𝓡 4) ∞ (fun y => point x d S (e y)) z → ∀ v : P,
    fderiv ℝ (fun y => isometry x d S hS hAb anchor (e y) A) z v +
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (point x d S (e z))
        (mfderiv 𝓘(ℝ,P) (𝓡 4) (fun y => point x d S (e y)) z v)
        (isometry x d S hS hAb anchor (e z) A) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP v
  let line : ℝ → P := fun r => z + r • v
  have hl : HasDerivAt line v 0 := by
    have h := (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    change HasDerivAt line (0 + 1 • v) 0 at h
    simpa only [zero_add, one_smul] using h
  have hl0 : line 0 = z := by simp only [line, zero_smul, add_zero]
  have hls : ContDiffAt ℝ ∞ line 0 :=
    contDiff_const.contDiffAt.add (contDiff_id.contDiffAt.smul contDiff_const.contDiffAt)
  have heline : ContinuousAt (e ∘ line) 0 := by
    apply ContinuousAt.comp _ hls.continuousAt
    simpa only [hl0] using he
  have hpline : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun r => point x d S (e (line r))) 0 := by
    have hp0 : ContMDiffAt 𝓘(ℝ,P) (𝓡 4) ∞ (fun y => point x d S (e y)) (line 0) := by
      simpa only [hl0] using hP
    simpa only [Function.comp_def] using hp0.comp 0 hls.contMDiffAt
  let G := fun y => isometry x d S hS hAb anchor (e y) A
  have hsm := column_smoothAt x d S hS hAb anchor hPositive D20 e z he A hP
  have hG : HasDerivAt (G ∘ line) (fderiv ℝ G z v) 0 := by
    have hh : HasFDerivAt G (fderiv ℝ G z) (line 0) := by
      rw [hl0]
      exact (hsm.differentiableAt (by simp)).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hl
  have hdp : HasMFDerivAt 𝓘(ℝ,P) (𝓡 4) (fun y => point x d S (e y)) (line 0)
      (mfderiv 𝓘(ℝ,P) (𝓡 4) (fun y => point x d S (e y)) z) := by
    rw [hl0]
    exact (hP.mdifferentiableAt (by simp)).hasMFDerivAt
  have hchain := (hdp.comp 0 hl.hasFDerivAt.hasMFDerivAt).mfderiv
  have hpush : mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (fun r => point x d S (e (line r))) 0 1 =
      mfderiv 𝓘(ℝ,P) (𝓡 4) (fun y => point x d S (e y)) z v := by
    have hh := congrArg (fun L : ℝ →L[ℝ] Model 4 => L 1) hchain
    change mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (fun r => point x d S (e (line r))) 0 1 =
      mfderiv 𝓘(ℝ,P) (𝓡 4) (fun y => point x d S (e y)) z
        ((ContinuousLinearMap.toSpanSingleton ℝ v) 1) at hh
    simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using hh
  have hp := curve_parallel x d S hS hAb anchor hPositive D20 (e ∘ line) 0 heline
    (by simpa only [Function.comp_def,hl0] using ht) A hpline
  change deriv (G ∘ line) 0 +
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (point x d S (e (line 0)))
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (fun r => point x d S (e (line r))) 0 1) (G (line 0)) = 0 at hp
  rw [hG.deriv, hpush, hl0] at hp
  exact hp
end Parameter

#print axioms curve_parallel
#print axioms parallel_along
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingGlobal
