import P030ExactOutgoingBallJacobian
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! CP031 source-only: original selected outgoing D8 metric in both actual
ball tangent slots, retaining the already checked CP030 J-only witness. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Outgoing809 Geometry.GG02.OutgoingFields809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 SourceActualCapProjectionMetric001
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPieceDiffeomorph001
open GG08Reentry1033 GG08Reentry1041

attribute [local instance]
  KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas.actualBallChartedSpace

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor)

/-- In the very same original witness as the already checked physical
Jacobian, both D8 metric slots are the pullback of the actual ball
metric from Q.g. The distinct dictionary construction is compared in
the literal ClosedBall4-valued germ, not by asserting the lifts equal. -/
theorem outgoingExactBallMetricSlots
    (i : Q.D7.native.Chart) (q : actual962FullPiece x d n)
    (hi : Q.D7.charts.finite.index i = .inl q) (z : E4)
    (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion) :
    ∃ l : E4 → outgoingComplementOpen x d,
      let f : E4 → ClosedBall4 := actualOutgoingClosedBallPoint x d ∘ l
      let E := mfderiv (𝓡∂ 4) (𝓡 4) (fun b : ClosedBall4 => b.val) (f z)
      let K := mfderiv (𝓡 4) (𝓡∂ 4) f z
      ((fun t => (f t).val) =ᶠ[𝓝 z] outgoingCapAmbient x d n S hn q) ∧
      fderiv ℝ (outgoingCapAmbient x d n S hn q) z = E.comp K ∧
      ∀ u v : E4, Q.D8.metric.tensor i z u v =
        capDownstairsMetric x d n hn Q.g (f z) (K u) (K v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨l₁, hGerm₁, hJ⟩ := outgoingExactBallJacobian x d n S hn anchor Q i q hi z hz hr
  let f₁ : E4 → ClosedBall4 := actualOutgoingClosedBallPoint x d ∘ l₁
  have c : Q.D7.charts.chart i = outgoing809NormalizedChart x d n S hn q := by
    simp only [GG06Data.chart, hi, normalized809Family]
  have hc (t : E4) : Q.D7.native.projection i t = (Q.D7.charts.chart i).projection t := by
    rw [GG07Data.literal_projection]
  have hz' : z ∈ (Q.D7.charts.chart i).domain := by
    simpa only [GG07Data.literal_domain] using hz
  have hr' : (Q.D7.charts.chart i).projection z ∉ actualTwoCapDivisor x d S.completion := by
    simpa only [hc z] using hr
  have hoz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain := by
    simpa only [c] using hz'
  have hor : (outgoing809NormalizedChart x d n S hn q).projection z ∉
      actualTwoCapDivisor x d S.completion := by
    simpa only [c] using hr'
  obtain ⟨P, hp, hpz⟩ := P026GG29Ordinary.patch_exists (D7 := Q.D7) i z hz hr
  have hpost (t : E4) (ht : t ∈ P.map.source) :
      (P.map t).val = (Q.D7.charts.chart i).projection t := by
    calc
      (P.map t).val = Q.D7.native.projection P.index t := P.projection t ht
      _ = Q.D7.native.projection i t := by rw [hp]
      _ = _ := hc t
  have hout (t : E4) (ht : t ∈ P.map.source)
      (_ : t ∈ (outgoing809NormalizedChart x d n S hn q).domain) :
      (P.map t).val = (outgoing809NormalizedChart x d n S hn q).projection t := by
    simpa only [c] using hpost t ht
  obtain ⟨l₂, U, hUo, hzU, hl₂, hBall, hRegular⟩ :=
    outgoing1041_dictionary_lift x d n S hn q z hoz hor P.map hpz hout
  let f₂ : E4 → ClosedBall4 := actualOutgoingClosedBallPoint x d ∘ l₂
  let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
  let r := (retained950NativeGauge a).symm
  have hGerm₂ : (fun t => (f₂ t).val) =ᶠ[𝓝 z] outgoingCapAmbient x d n S hn q := by
    filter_upwards [hUo.mem_nhds hzU] with t ht
    change (actualOutgoingClosedBallPoint x d (l₂ t)).val =
      (capBranchedProjection x d n (actual962Chart x d n hn q (r t))).val
    exact congrArg (fun b : ClosedBall4 => b.val) (hBall t ht)
  have hfGerm : f₁ =ᶠ[𝓝 z] f₂ := by
    have hGerm₁' : (fun t => (f₁ t).val) =ᶠ[𝓝 z] outgoingCapAmbient x d n S hn q := hGerm₁
    filter_upwards [hGerm₁'.trans hGerm₂.symm] with t ht
    exact Subtype.ext ht
  have hb : f₁ z = f₂ z := hfGerm.self_of_nhds
  have hBallSmooth : MDifferentiableAt (𝓡 4) (𝓡∂ 4)
      (actualOutgoingClosedBallPoint x d) (l₂ z) :=
    (actualOutgoingClosedBallPoint_smooth x d).contMDiffAt.mdifferentiableAt (by simp)
  have hf₂ : MDifferentiableAt (𝓡 4) (𝓡∂ 4) f₂ z := hBallSmooth.comp z hl₂
  have hMf₁ : HasMFDerivAt (𝓡 4) (𝓡∂ 4) f₁ z (mfderiv (𝓡 4) (𝓡∂ 4) f₂ z) :=
    hf₂.hasMFDerivAt.congr_of_eventuallyEq_abuse hfGerm
  have hK : (mfderiv (𝓡 4) (𝓡∂ 4) f₁ z : E4 →L[ℝ] E4) =
      mfderiv (𝓡 4) (𝓡∂ 4) f₂ z := hMf₁.mfderiv
  obtain ⟨_σ, _W, _V, gX, _phys, _hb, _hw, _hi, _res, res, law, _⟩ := Q.physical
  let I := outgoingComplementInclusion x d S.completion
  let C := outgoingPieceDiffeomorph x d S.completion (l₂ z)
  have hC : (C : outgoingComplementOpen x d → ActualTwoCapComplement x d S.completion) = I :=
    funext (outgoingPieceDiffeomorph_apply x d S.completion (l₂ z))
  have hI : MDifferentiableAt (𝓡 4) (𝓡 4) I (l₂ z) := by
    rw [← hC]
    exact (C.contMDiffOn_toFun.contMDiffAt (C.open_source.mem_nhds
      (outgoingPieceDiffeomorph_mem_source x d S.completion (l₂ z) (l₂ z)))).mdifferentiableAt (by simp)
  have hPGerm : (P.map : E4 → ActualTwoCapComplement x d S.completion) =ᶠ[𝓝 z] I ∘ l₂ := by
    filter_upwards [hUo.mem_nhds hzU] with t ht
    exact hRegular t ht
  have hPder := hPGerm.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp z hI hl₂] at hPder
  have hK₂ : mfderiv (𝓡 4) (𝓡∂ 4) f₂ z =
      (mfderiv (𝓡 4) (𝓡∂ 4) (actualOutgoingClosedBallPoint x d) (l₂ z)).comp
        (mfderiv (𝓡 4) (𝓡 4) l₂ z) :=
    mfderiv_comp z hBallSmooth hl₂
  have metric₂ (u v : E4) : Q.D8.metric.tensor i z u v =
      capDownstairsMetric x d n hn Q.g (f₂ z)
        (mfderiv (𝓡 4) (𝓡∂ 4) f₂ z u) (mfderiv (𝓡 4) (𝓡∂ 4) f₂ z v) := by
    have hMetric := law i z hz' hr' P.map hpz (fun t ht _ => hpost t ht) u v
    rw [hPGerm.self_of_nhds, hPder] at hMetric
    rw [hK₂]
    exact hMetric.symm.trans (outgoing1033_same_gX_two_slots x d n S hn Q.D7.charts.beta
      Q.g gX res (l₂ z) (mfderiv (𝓡 4) (𝓡 4) l₂ z u) (mfderiv (𝓡 4) (𝓡 4) l₂ z v))
  refine ⟨l₁, hGerm₁, hJ, ?_⟩
  intro u v
  let K₁ : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡∂ 4) f₁ z
  let K₂ : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡∂ 4) f₂ z
  let slot (b : ClosedBall4) (K : E4 →L[ℝ] E4) : ℝ :=
    capDownstairsMetric x d n hn Q.g b (K u) (K v)
  have hslot : slot (f₁ z) K₁ = slot (f₂ z) K₂ := by
    calc
      slot (f₁ z) K₁ = slot (f₂ z) K₁ :=
        congrArg (fun b : ClosedBall4 => slot b K₁) hb
      _ = slot (f₂ z) K₂ :=
        congrArg (fun K : E4 →L[ℝ] E4 => slot (f₂ z) K) hK
  change Q.D8.metric.tensor i z u v = slot (f₁ z) K₁
  have hMetric₂ : Q.D8.metric.tensor i z u v = slot (f₂ z) K₂ := metric₂ u v
  exact hMetric₂.trans hslot.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
