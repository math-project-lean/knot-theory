import KnotHolonomy.ContractRevision20261110.SourceActualIncomingCoverDerivative001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapGauge001
import KnotHolonomy.ContractRevision20261110.SourceOpenInclusionSmooth001

/-!
Actual local partial diffeomorphisms of the SAME punctured incoming ball
projection C_n. Both source and target are the ordinary fixed divisor
complement. These are derived from the already verified actual ambient
inverse-function theorem and two literal open inclusions. No local-inverse,
covering, metric, or SOURCE supplier hypothesis is added.

This is the derivative input for descent of the full-axis upstairs metric;
restricting that metric to the downstairs complement is not its descent.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingOrdinaryCover001
open KnotHolonomy.Dots.SharedGeometry
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open SourceActualIncomingCoverDerivative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeCapGauge001 SourceOpenInclusionSmooth001

def incomingOrdinaryAmbientInclusion (a : incomingComplementOpen) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) incomingComplementOpen E4 ∞ :=
  (openInclusionPartialDiffeomorph (𝓡 4) incomingComplementOpen a).trans
    (openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall a.val)

theorem incomingOrdinaryAmbientInclusion_apply (a q : incomingComplementOpen) :
    incomingOrdinaryAmbientInclusion a q = q.val.val := rfl

theorem incomingOrdinaryAmbientInclusion_source (a q : incomingComplementOpen) :
    q ∈ (incomingOrdinaryAmbientInclusion a).source := ⟨mem_univ _, mem_univ _⟩

theorem actualIncomingOrdinaryProjection_exists_localDiffeomorph
    (n : ℕ) (hn : 0 < n) (q : incomingComplementOpen) :
    ∃ e : PartialDiffeomorph (𝓡 4) (𝓡 4) incomingComplementOpen incomingComplementOpen ∞,
      q ∈ e.source ∧ ∀ y, e y = actualIncomingNativeCapProjection n y := by
  obtain ⟨f, hf, hq, _, hfs, hfi⟩ := incomingNativeCover_exists_localInverse n hn q.val.val
    (actualIncomingCapNormal_ne_zero q)
  let f' : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞ :=
    { f.toPartialEquiv with
      open_source := f.open_source
      open_target := f.open_target
      contMDiffOn_toFun := hfs.contMDiffOn
      contMDiffOn_invFun := hfi.contMDiffOn }
  let J := incomingOrdinaryAmbientInclusion q
  let e := (J.trans f').trans J.symm
  have hread (y : incomingComplementOpen) :
      f' (J y) = J (actualIncomingNativeCapProjection n y) := hf y.val.val
  have htarget : f' (J q) ∈ J.target := by
    rw [hread]
    exact J.map_source (incomingOrdinaryAmbientInclusion_source q _)
  refine ⟨e, ⟨⟨incomingOrdinaryAmbientInclusion_source q q, hq⟩, htarget⟩, ?_⟩
  intro y
  change J.symm (f' (J y)) = _
  rw [hread]
  exact J.left_inv (incomingOrdinaryAmbientInclusion_source q _)

def actualIncomingOrdinaryProjectionChart (n : ℕ) (hn : 0 < n)
    (q : incomingComplementOpen) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) incomingComplementOpen incomingComplementOpen ∞ :=
  (actualIncomingOrdinaryProjection_exists_localDiffeomorph n hn q).choose

theorem actualIncomingOrdinaryProjectionChart_source (n : ℕ) (hn : 0 < n)
    (q : incomingComplementOpen) :
    q ∈ (actualIncomingOrdinaryProjectionChart n hn q).source :=
  (actualIncomingOrdinaryProjection_exists_localDiffeomorph n hn q).choose_spec.1

theorem actualIncomingOrdinaryProjectionChart_apply (n : ℕ) (hn : 0 < n)
    (a q : incomingComplementOpen) :
    actualIncomingOrdinaryProjectionChart n hn a q = actualIncomingNativeCapProjection n q :=
  (actualIncomingOrdinaryProjection_exists_localDiffeomorph n hn a).choose_spec.2 q

theorem actualIncomingOrdinaryProjectionChart_toFun (n : ℕ) (hn : 0 < n)
    (a : incomingComplementOpen) :
    (actualIncomingOrdinaryProjectionChart n hn a : incomingComplementOpen → incomingComplementOpen) =
      actualIncomingNativeCapProjection n :=
  funext (actualIncomingOrdinaryProjectionChart_apply n hn a)

theorem actualIncomingOrdinaryProjection_isLocalDiffeomorph (n : ℕ) (hn : 0 < n) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (actualIncomingNativeCapProjection n) := by
  intro q
  rw [← actualIncomingOrdinaryProjectionChart_toFun n hn q]
  exact (actualIncomingOrdinaryProjectionChart n hn q).isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
    (actualIncomingOrdinaryProjectionChart_source n hn q)

def actualIncomingOrdinaryDerivativeEquiv (n : ℕ) (hn : 0 < n)
    (q : incomingComplementOpen) :
    TangentSpace (𝓡 4) q ≃L[ℝ] TangentSpace (𝓡 4) (actualIncomingNativeCapProjection n q) :=
  (actualIncomingOrdinaryProjection_isLocalDiffeomorph n hn q).mfderivToContinuousLinearEquiv (by simp)

theorem actualIncomingOrdinaryDerivativeEquiv_apply (n : ℕ) (hn : 0 < n)
    (q : incomingComplementOpen) (v : TangentSpace (𝓡 4) q) :
    actualIncomingOrdinaryDerivativeEquiv n hn q v =
      mfderiv (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection n) q v := rfl

theorem actualIncomingOrdinaryProjectionChart_target_cover (n : ℕ) (hn : 0 < n)
    (y : incomingComplementOpen) :
    ∃ q, y ∈ (actualIncomingOrdinaryProjectionChart n hn q).target := by
  obtain ⟨q, rfl⟩ := actualIncomingNativeCapProjection_surjective n hn y
  have h := (actualIncomingOrdinaryProjectionChart n hn q).map_source
    (actualIncomingOrdinaryProjectionChart_source n hn q)
  rw [actualIncomingOrdinaryProjectionChart_apply] at h
  exact ⟨q, h⟩

#print axioms actualIncomingOrdinaryProjection_exists_localDiffeomorph
#print axioms actualIncomingOrdinaryProjection_isLocalDiffeomorph
#print axioms actualIncomingOrdinaryDerivativeEquiv
#print axioms actualIncomingOrdinaryProjectionChart_target_cover
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingOrdinaryCover001
