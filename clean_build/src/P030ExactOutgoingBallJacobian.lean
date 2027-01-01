import P030ExactSelectedCapSigns
import P026GG29OrdinaryPatches
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Source-only CP030, narrowed from CP029. Only the actual selected
outgoing closed-ball derivative factorization is in this module. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Outgoing809 Geometry.GG02.OutgoingFields809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 GG08Reentry1041

attribute [local instance]
  KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas.actualBallChartedSpace

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

private def outgoingExactBallVal : ClosedBall4 → E4 := fun b => b.val

variable (Q : C0 x d n S hn anchor)

/-- Choose the genuine CP881 lift of this same original selected D7
regular outgoing chart. The Euclidean physical derivative factors
through the actual corner tangent derivative and the literal inclusion
of that ball into ambient E4. No chart derivative at the branch axis. -/
theorem outgoingExactBallJacobian
    (i : Q.D7.native.Chart) (q : actual962FullPiece x d n)
    (hi : Q.D7.charts.finite.index i = .inl q) (z : E4)
    (hz : z ∈ Q.D7.native.domain i)
    (hr : Q.D7.native.projection i z ∉ actualTwoCapDivisor x d S.completion) :
    ∃ l : E4 → outgoingComplementOpen x d,
      let f : E4 → ClosedBall4 := actualOutgoingClosedBallPoint x d ∘ l
      let E := mfderiv (𝓡∂ 4) (𝓡 4) (fun b : ClosedBall4 => b.val) (f z)
      let K := mfderiv (𝓡 4) (𝓡∂ 4) f z
      ((fun t => (f t).val) =ᶠ[𝓝 z] outgoingCapAmbient x d n S hn q) ∧
        fderiv ℝ (outgoingCapAmbient x d n S hn q) z = E.comp K := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hd : z ∈ (outgoing809NormalizedChart x d n S hn q).domain := by
    rw [GG07Data.literal_domain] at hz
    change z ∈ (normalized809Family x d n S hn Q.D7.charts.beta
      (Q.D7.charts.finite.index i)).domain at hz
    simpa only [hi, normalized809Family] using hz
  have proj (t : E4) : Q.D7.native.projection i t =
      (outgoing809NormalizedChart x d n S hn q).projection t := by
    rw [GG07Data.literal_projection]
    change (normalized809Family x d n S hn Q.D7.charts.beta
      (Q.D7.charts.finite.index i)).projection t = _
    simp only [hi, normalized809Family]
  have hreg : (outgoing809NormalizedChart x d n S hn q).projection z ∉
      actualTwoCapDivisor x d S.completion := by
    simpa only [proj z] using hr
  obtain ⟨P, hp, hpz⟩ := P026GG29Ordinary.patch_exists (D7 := Q.D7) i z hz hr
  have hpost (t : E4) (ht : t ∈ P.map.source)
      (_ : t ∈ (outgoing809NormalizedChart x d n S hn q).domain) :
      (P.map t).val = (outgoing809NormalizedChart x d n S hn q).projection t := by
    calc
      (P.map t).val = Q.D7.native.projection P.index t := P.projection t ht
      _ = Q.D7.native.projection i t := by rw [hp]
      _ = _ := proj t
  obtain ⟨l, U, ho, hU, hl, hball, _hXreg⟩ :=
    outgoing1041_dictionary_lift x d n S hn q z hd hreg P.map hpz hpost
  let f : E4 → ClosedBall4 := actualOutgoingClosedBallPoint x d ∘ l
  let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
  let r := (retained950NativeGauge a).symm
  have hGerm : (outgoingExactBallVal ∘ f) =ᶠ[𝓝 z] outgoingCapAmbient x d n S hn q := by
    filter_upwards [ho.mem_nhds hU] with t ht
    change outgoingExactBallVal (actualOutgoingClosedBallPoint x d (l t)) =
      (capBranchedProjection x d n (actual962Chart x d n hn q (r t))).val
    exact congrArg outgoingExactBallVal (hball t ht)
  have hFoot : MDifferentiableAt (𝓡 4) (𝓡∂ 4) f z :=
    ((actualOutgoingClosedBallPoint_smooth x d).contMDiffAt.mdifferentiableAt (by simp)).comp z hl
  have hValSmooth : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ outgoingExactBallVal := by
    change ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (fun b : ClosedBall4 => b.val)
    exact KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothInclusion.actualBallSubtype_contMDiff
  have hVal : MDifferentiableAt (𝓡∂ 4) (𝓡 4) outgoingExactBallVal (f z) :=
    hValSmooth.contMDiffAt.mdifferentiableAt (by simp)
  let E := mfderiv (𝓡∂ 4) (𝓡 4) outgoingExactBallVal (f z)
  let K := mfderiv (𝓡 4) (𝓡∂ 4) f z
  have hChain : HasMFDerivAt (𝓡 4) (𝓡 4) (outgoingExactBallVal ∘ f) z (E.comp K) :=
    hVal.hasMFDerivAt.comp z hFoot.hasMFDerivAt
  have hAmbient : HasFDerivAt (outgoingExactBallVal ∘ f) (E.comp K) z :=
    hChain.hasFDerivAt
  have ambientDerivative : fderiv ℝ (outgoingExactBallVal ∘ f) z = E.comp K := by
    letI : T2Space E4 := (inferInstance : T2Space (EuclideanSpace ℝ (Fin 4)))
    exact hAmbient.fderiv
  exact ⟨l, hGerm, (hGerm.fderiv_eq (𝕜 := ℝ)).symm.trans ambientDerivative⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
