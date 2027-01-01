import K036RetainedPhysical

set_option linter.unusedSectionVars false


set_option maxHeartbeats 4500000
/-! Preserved helper: P043GlobalInverseRetainedColumnEnergy. -/
section P043GlobalRetainedEnergyAssemblyPart6


/-! Actual inverse retained local energy, all ranks and all derivative orders. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 16384
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalInverseRetainedColumnEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "J0" => P026NoncapBundle.Index x d n S
local notation "D0" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
variable (r : ℕ)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (a : OriginalCore S r R)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : ∀j : P026NoncapBundle.Index x d n S,∀z,z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain→
    P043RotationNoncap.ordered x d n S R a j z=
      (P043RotationPhysicalCutoff.fC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
        s (.inr (.inr j)) z)
private theorem inverseRetainedScaledRead
    {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ}
    (coord : V ≃ₗᵢ[ℝ] W) (rho : ℝ)
    (raw core : P026TensorAllSlots.Tensor r E V)
    (original selected : P026TensorAllSlots.Tensor r E W)
    (hraw : ∀ v, coord (raw v) = original v)
    (hread : original = rho • selected)
    (hadded : ∀ v, coord (core v) = selected v) :
    raw = rho • core := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hLeft := (hraw v).trans
    ((congrArg (fun T : P026TensorAllSlots.Tensor r E W => T v) hread).trans
      (ContinuousMultilinearMap.smul_apply selected rho v))
  have hRight :=
    (congrArg (fun T : V => coord T) (ContinuousMultilinearMap.smul_apply core rho v)).trans
      ((map_smul coord rho (core v)).trans (congrArg (fun T : W => rho • T) (hadded v)))
  exact coord.injective (hLeft.trans hRight.symm)

private theorem inverseRetainedJetEnergyCongr
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    {r dim : ℕ} (raw scaled : E → P026TensorAllSlots.Tensor r E V)
    {U : Set E} (hU : IsOpen U) (h : EqOn raw scaled U)
    (m : ℕ) (frame : Fin dim → E) (y : E) (hy : y ∈ U) :
    jetEnergy Γ A raw m frame y = jetEnergy Γ A scaled m frame y :=
  Finset.sum_congr rfl (fun k _ =>
    congrArg (coefficientEnergy frame) (jet_congrOn Γ A raw scaled hU h k hy))


def at_retained_chart (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric f k i z)≤B)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (j : J0) (y : E4) (hy : y∈(D7 (.inr (.inr j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hp : w.Q.D7.native.projection i z=(D7 (.inr (.inr j))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) :=
  let jj : J := .inr (.inr j)
  let i0 : Fin (w.Q.D7.charts.finite.size + 1) := 0
  -- Local aliases of the unchanged original selected-fibre structures.
  letI : NormedAddCommGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))
  letI : InnerProductSpace ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))
  letI : NormedSpace ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace
  letI : Module ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace.toModule
  letI : MulAction ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace.toModule.toDistribMulAction.toMulAction
  letI actualFibreTopologicalAddGroup : IsTopologicalAddGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @SeminormedAddCommGroup.toIsTopologicalAddGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      (selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toSeminormedAddCommGroup
  letI : ContinuousAdd (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := actualFibreTopologicalAddGroup.toContinuousAdd
  letI : AddCommMonoid (NativeOrdered 4 r (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.addCommMonoid (R := ℝ) (M₁ := fun _ : Fin r => NativeE 4) (M₂ := (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))))
  letI : TopologicalSpace (NativeOrdered 4 r (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.instTopologicalSpace (𝕜 := ℝ) (E := fun _ : Fin r => NativeE 4) (F := (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))))
  letI actualFibreIsBoundedSMul : IsBoundedSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @NormedSpace.toIsBoundedSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) inferInstance
      (selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toSeminormedAddCommGroup
      (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace
  letI actualFibreContinuousSMul : ContinuousSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @IsBoundedSMul.continuousSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      inferInstance inferInstance inferInstance inferInstance inferInstance actualFibreIsBoundedSMul
  letI actualFibreContinuousConstSMul : ContinuousConstSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @ContinuousSMul.continuousConstSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      inferInstance inferInstance inferInstance actualFibreContinuousSMul
  letI : SMul ℝ (NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.instSMul (R' := ℝ) (A := ℝ)
      (M₁ := fun _ : Fin r => NativeE 4)
      (M₂ := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
  let Vj := selectedFibre x d n S hS hAb anchor hn (D7 jj) i0
  let U := (D7 jj).native.domain i0
  let rho : E4 → ℝ := fun u => f ((D7 jj).native.projection i0 u)
  let raw := P043GlobalNoncapMultiplier.raw x d n S hS hAb anchor hn (D7 jj) R a i0 j
  let t := P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj
  let coreValue := t.val i0
  let scaled := fun u : E4 => rho u • coreValue u
  let Cj := D01NativeCore.originalCoefficients (D7 jj).native (D8 jj).metric (FA jj)
    (selectedCoefficients x d S hS hAb anchor hn (D7 jj))
  let Γ : E4 → E4 →L[ℝ] E4 →L[ℝ] E4 := Cj.christoffel i0
  let A : E4 → E4 →L[ℝ] Vj →L[ℝ] Vj := Cj.coefficient i0
  let e0 := Geometry.GG37.nativeMetricFrame (D7 jj).native (D8 jj).metric i0 y
  let hsmooth : ContDiffOn ℝ ∞ rho U := by
    let smoothAtBeta := fun beta : ℝ =>
      ContDiffOn ℝ ∞
        (fun u : E4 => f ((normalized809Family x d n S hn beta jj).projection u))
        (normalized809Family x d n S hn beta jj).domain
    have hbeta : w.Q.D7.charts.beta = w.B.D.charts.beta :=
      congrArg (fun D : GG07Data x d n S hn => D.charts.beta) w.chart_eq
    have hsOriginal : smoothAtBeta w.B.D.charts.beta :=
      P043RotationPhysicalCutoff.compact_f_smooth x d n S hn anchor w.B jj
    have hsFixed : smoothAtBeta w.Q.D7.charts.beta :=
      (congrArg smoothAtBeta hbeta).mpr hsOriginal
    exact hsFixed
  let hraw : EqOn raw scaled U := fun u hu =>
    inverseRetainedScaledRead (E := E4) (V := Vj) (W := AdjointModel) (r := r)
      (selectedCoordinates x d n S hS hAb anchor hn (D7 jj) i0)
      (rho u) (raw u) (coreValue u) (P043RotationNoncap.ordered x d n S R a j u) (s jj u)
      (fun v => P043GlobalNoncapMultiplier.raw_read x d n S hS hAb anchor hn
        (D7 jj) R a i0 j u v)
      (hread j u hu)
      (fun v => P043GlobalAddedChartEnergy.added_core_value x d n S hn anchor w hS hAb pos hR
        r s hsm hcov jj u hu v)
  let hjet : jetEnergy Γ A raw m e0 y = jetEnergy Γ A scaled m e0 y :=
    inverseRetainedJetEnergyCongr (E := E4) (V := Vj) Γ A raw scaled ((D7 jj).native.domain_open i0)
      hraw m e0 y hy
  let hbound := scalar_mul_jet_energy_bound Γ A ((D7 jj).native.domain_open i0)
    (P026LC.nativeLC_smooth (D7 jj).native (D8 jj).metric i0)
    (selectedCoefficients_smooth x d S hS hAb anchor hn (D7 jj) i0)
    rho coreValue hsmooth (NativeCompactCore.core_smooth t i0) m y hy e0 B hB
    (fun k hk => hb jj k hk i0 y hy)
  let hRawEnergy := P043GlobalNoncapMultiplier.raw_energy x d n S hS hAb anchor hn (D7 jj)
    R a w.Q.g (D8 jj) (D28 jj).model (D31 jj) i0 j rfl m y hy
  let hJetNative := nativeJetEnergy_eq_jetEnergy
    (D01NativeCore.originalCoefficients (D7 jj).native (D8 jj).metric (FA jj)
      (selectedCoefficients x d S hS hAb anchor hn (D7 jj))) (D8 jj).metric
    (P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj)
    m (0 : Fin (w.Q.D7.charts.finite.size + 1)) y
  let hAdded := P043GlobalAddedChartEnergy.energy_at_added x d n S hn anchor w hS hAb pos hR
    r s hsm hcov jj m i z y hz hy hp
  let hOriginalToScaled := hRawEnergy.symm.trans hjet
  let hJetToBase := hJetNative.symm.trans hAdded.symm
  let hWeighted := congrArg (fun E : ℝ => (multiplierBudget 4 r m B)^2 * E) hJetToBase
  le_of_eq_of_le hOriginalToScaled (le_of_le_of_eq hbound hWeighted)

#print axioms at_retained_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalInverseRetainedColumnEnergy

end
end P043GlobalRetainedEnergyAssemblyPart6
