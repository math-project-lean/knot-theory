import P043GlobalAddedChartJets
import P043GlobalSelectedPairingReadback

set_option linter.unusedSectionVars false


/-! Every original compact core defined by a genuine full normalized
family has exactly the same all-order energy in a finite selection with
one original chart added. Old charts retain the identical fields and
coefficient connection; the true Levi-Civita equality follows from the
already proved actual metric readback. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043NativeMultiplierEnergy NativeFiniteJets
open P043GlobalSelectedPairingReadback
universe u v



variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance pairingNativeTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance pairingNativeHausdorff : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance pairingNativeCompact : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "D0" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "D29" j => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "CA" j => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
variable (r : ℕ) (s : (Normalized809Index x d n S)→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=((P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)).E A z (s i z v))


/-! Exact reducible names for the two existing original native pairings. -/
set_option backward.isDefEq.respectTransparency true in
private abbrev addedOldPairingLiteral (j : J) (a : ℕ) (i : w.Q.D7.native.Chart)
    (z : E4) : ℝ :=
    @nativeJetPairing (ActualTwoCapAttachment x d S.completion)
      (Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion)
      (D7 j).native (FA j)
      (selectedFibreNormed x d n S hS hAb anchor hn (D7 j))
      (selectedFibreInner x d n S hS hAb anchor hn (D7 j))
      (D28 j).native r ((D29 j).tensor.ordered r) (CA j) (D8 j).metric
      (addedCore x d n S hn anchor w hS hAb pos hR r s hsm (@hcov) j)
      (addedCore x d n S hn anchor w hS hAb pos hR r s hsm (@hcov) j) a i.succ z

set_option backward.isDefEq.respectTransparency true in
private abbrev baseOldPairingLiteral (a : ℕ) (i : w.Q.D7.native.Chart)
    (z : E4) : ℝ :=
    @nativeJetPairing (ActualTwoCapAttachment x d S.completion)
      (Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion)
      w.Q.D7.native F0
      (selectedFibreNormed x d n S hS hAb anchor hn w.Q.D7)
      (selectedFibreInner x d n S hS hAb anchor hn w.Q.D7)
      (D0).D28.native r ((D0).D29.tensor.ordered r) C0 w.Q.D8.metric
      (baseCore x d n S hn anchor w hS hAb pos hR r s hsm (@hcov))
      (baseCore x d n S hn anchor w hS hAb pos hR r s hsm (@hcov)) a i z


/-! Diagnostic rendering only: pp.raw bypasses expression delaboration.
pp.raw.maxDepth bounds raw syntax output, not raw Expr output. -/
set_option pp.raw true in
set_option pp.raw.maxDepth 12 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency true in
theorem old_pairing (j : J) (a : ℕ) (i : w.Q.D7.native.Chart) (z : E4) :
    addedOldPairingLiteral x d n S hn anchor w hS hAb pos hR r s hsm hcov j a i z =
    baseOldPairingLiteral x d n S hn anchor w hS hAb pos hR r s hsm hcov a i z := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    pure ()
  have hWhole := @nativeJetSelfPairing_congr
    (ActualTwoCapAttachment x d S.completion)
    (Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion)
    (D7 j).native w.Q.D7.native (FA j) F0
    (selectedFibreNormed x d n S hS hAb anchor hn (D7 j))
    (selectedFibreInner x d n S hS hAb anchor hn (D7 j))
    (selectedFibreNormed x d n S hS hAb anchor hn w.Q.D7)
    (selectedFibreInner x d n S hS hAb anchor hn w.Q.D7)
    (D28 j).native (D0).D28.native r
    ((D29 j).tensor.ordered r) ((D0).D29.tensor.ordered r)
    (CA j) C0 (D8 j).metric w.Q.D8.metric
    (addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov j)
    (baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov)
    a i.succ i z z
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let brief (t : Lean.Expr) : String :=
        let head := match t.consumeMData.getAppFn with
          | .const name _ => "const:" ++ toString name
          | .fvar _ => "fvar"
          | .mvar _ => "mvar"
          | .forallE .. => "forall"
          | .lam .. => "lambda"
          | .letE .. => "let"
          | .sort .. => "sort"
          | _ => "other"
        head ++ " args=" ++ toString t.getAppNumArgs ++
          " approxDepth=" ++ toString t.approxDepth ++ " hash=" ++ toString t.hash ++
          " hasExprMVar=" ++ toString t.hasExprMVar ++ " hasLevelMVar=" ++ toString t.hasLevelMVar
      let hId := Lean.mkIdent (Lean.Name.mkSimple "hWhole")
      let e ← Lean.Elab.Term.elabTerm hId none
      let ty ← Lean.Meta.inferType e
      let tyResolved ← Lean.instantiateMVars ty
      let goalResolved ← Lean.instantiateMVars (← g.getType)
      let opts ← Lean.MonadOptions.getOptions
      let core ← (read : Lean.Core.CoreM Lean.Core.Context)
      pure ()
  apply hWhole
  intro k
  have hj := old_jet x d n S hn anchor w hS hAb pos hR r s hsm hcov j k i z
  have hm : ((D8 j).metric.tensor i.succ z : E4→L[ℝ]E4→L[ℝ]ℝ) =
      (w.Q.D8.metric.tensor i z : E4→L[ℝ]E4→L[ℝ]ℝ) :=
    P043GlobalAddedChartData.old_metric x d n S hn anchor w hS j i z
  have hLeft := selectedNativeOrderedSelfPairingLiteral x d n S hS hAb anchor hn
    (D7 j) (r+k) (D8 j).metric i.succ z
    (orderedCovariantTensorJet (CA j)
      (addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov j) k i.succ z)
  have hRight := selectedNativeOrderedSelfPairingLiteral x d n S hS hAb anchor hn
    w.Q.D7 (r+k) w.Q.D8.metric i z
    (orderedCovariantTensorJet C0
      (baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov) k i z)
  have hMiddle := selectedSelfPairingLiteral_congr x d n S hS hAb anchor hn
    (D7 j) w.Q.D7 i.succ i rfl (r+k)
    ((D8 j).metric.tensor i.succ z) (w.Q.D8.metric.tensor i z)
    (orderedCovariantTensorJet (CA j)
      (addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov j) k i.succ z)
    (orderedCovariantTensorJet C0
      (baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov) k i z)
    hm (heq_of_eq hj)
  have hChain := hLeft.trans (hMiddle.trans hRight.symm)
  exact hChain


#print axioms old_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartEnergy
