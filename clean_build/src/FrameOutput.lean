import FastBound
import JetOutput
import OriginalD31Symbol
import GeometryLocalizationFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 10000

open scoped BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open NativeInvariantSmoothing P038Commutator
open KnotHolonomy.P007I13.GaugeTrace

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

variable (Q : P026OriginalContext.C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local notation "A" => Q.D7.native
local notation "F" => GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "g" => Q.D8.metric
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR
local notation "target" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn Q hR
local notation "readout" => P038Geometry.originalTargetReadout x d n S hS hAb pos anchor hn Q hR
local notation "ρ" => P038Geometry.originalHalfDensity x d n S anchor hn Q


theorem frame_output (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (T : NativeOrdered 4 2 ((F) i)) :
    (target) i z (Knot036.Cutoff.project (g) (H) i z T) =
      (ρ) i z •
        P038Geometry.originalTargetFrame x d n S hS hAb pos anchor hn Q hR i ⟨z, hz⟩
          (P038Commutator.originalOutput x d n S hS hAb pos anchor hn Q hR i z hz T) := by
  let e := Geometry.GG37.nativeMetricFrame (A) (g) i z
  let tt := P038Commutator.originalTrace x d n S hS hAb anchor hn Q i z T
  let aa := P038Commutator.originalProjectedAlternation x d n S hS hAb pos anchor hn Q hR i z T
  have hTrace : metricTrace (g) i z T = tt := by
    unfold tt metricTrace frameTrace P038Commutator.originalTrace
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change T (fun _ : Fin 2 => e j) = T ![e j, e j]
    exact congrArg (fun v : Fin 2 → E4 => T v) (funext fun k => by fin_cases k <;> rfl)
  have hAlt : nativeSelfDualProjection (A) (F) (H) i z
      (realAlternationLinear 4 2 ((F) i) T) = aa := by
    first
    | rfl
    | simp only [aa, P038Commutator.originalProjectedAlternation,
        P038Commutator.originalAlternation, I06956.positiveProjection,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, nativeSelfDualProjection,
        realAlternationLinear] <;> rfl
  let zz : ↑((A).domain i) := ⟨z, hz⟩
  let a : NativeChartLocalization.genuineTargetFibre (H) (g) (N).D28.native i zz :=
    P038Commutator.originalOutput x d n S hS hAb pos anchor hn Q hR i z hz T
  have hOut := (Geometry.GG37.originalBuild x d n S hS hAb pos anchor hn Q hR).apply_formula i z hz
  have hZero : a.1 = -tt := by
    dsimp only [a, P038Commutator.originalOutput]
    rw [hOut] <;> rfl
  have hTwo : a.2.val = Real.sqrt 2 • aa := by
    dsimp only [a, P038Commutator.originalOutput]
    rw [hOut] <;> rfl
  have hProject : Knot036.Cutoff.project (g) (H) i z T = (a.1, a.2.val) := by
    apply Prod.ext
    · change -metricTrace (g) i z T = a.1
      exact (congrArg Neg.neg hTrace).trans hZero.symm
    · change Real.sqrt 2 • nativeSelfDualProjection (A) (F) (H) i z
        (realAlternationLinear 4 2 ((F) i) T) = a.2.val
      exact (congrArg (fun p : NativeAlternating 4 2 ((F) i) => Real.sqrt 2 • p) hAlt).trans hTwo.symm
  have hRead := P038Geometry.originalTargetFrame_readout x d n S hS hAb pos anchor hn Q hR i zz a
  have hPhysical : (target) i z (Knot036.Cutoff.project (g) (H) i z T) =
      (ρ) i z • (readout) i z (Knot036.Cutoff.project (g) (H) i z T) := by
    simp only [P038Geometry.originalPhysicalTarget, ContinuousLinearMap.smul_apply]
  have hReplace := congrArg
    (fun p : (F) i × NativeAlternating 4 2 ((F) i) => (ρ) i z • (readout) i z p) hProject
  exact hPhysical.trans (hReplace.trans (congrArg (fun p : EuclideanSpace ℝ (Fin 12) => (ρ) i z • p) hRead.symm))

#print axioms frame_output
end Knot036.Chart
