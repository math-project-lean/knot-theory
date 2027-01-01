import P043OriginalEndBoundaryCompare
import P043OriginalNativeGaugeParallel

/-! Transport the actual P012 incoming gauge equation along the unchanged
original end connection. Only the literal boundary point and its true
differential matter; the new end clock may be any time greater than one. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingTimeParallel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeProductEndAdjointFrame
open PositiveWeightSupply
open Geometry.GG13 Geometry.GG13CoverNative Geometry.GG20
open P026Ordinary
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "Params" => Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d
local notation "W" => Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion

theorem gauge_parallel (aEnd : physicalEndOpen S.completion false)
    (P : Model 4 → Complement S.completion) (R : Model 4 → Params) (z : Model 4)
    (hRmap : ContMDiffAt (𝓡 4) Ip ∞ R z) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    MDifferentiableAt (𝓡 4) (𝓡 4) P z →
    MDifferentiableAt (𝓡 4) (𝓡 3) (endBoundary S.completion false aEnd) (P z) →
    MDifferentiableAt (𝓡 4) (𝓡 3) (endBoundary S.completion false aEnd) (W (R z)) →
    (endBoundary S.completion false aEnd ∘ (W ∘ R) =ᶠ[𝓝 z]
      endBoundary S.completion false aEnd ∘ P) →
    ∀(v : Model 4)(A : AdjointModel),
      fderiv ℝ (fun y=>Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R y) A) z v+
        actualEndBoundaryCoefficient (G:=S.completion) S.boundary false aEnd (P z)
          (mfderiv (𝓡 4) (𝓡 4) P z v)
          (Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R z) A)=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP hBP hBW he v A
  have hW := (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_smooth
    x d n S.completion (R z)).comp z hRmap
  have hc := P043OriginalEndBoundaryCompare.coefficient_along_eq
    S.completion S.boundary false aEnd (W ∘ R) P z
    (hW.mdifferentiableAt (by simp)) hP hBW hBP he v
  have hg := P026IncomingGlobal.gauge_parallel_along x d S hS hAb anchor hR aEnd
    (W ∘ R) R z hRmap v A Filter.EventuallyEq.rfl
  rw [hc] at hg
  exact hg

#print axioms gauge_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingTimeParallel
