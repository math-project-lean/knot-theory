import FrameTransfer
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold BigOperators

namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets
open P037OriginalSourceSections P037SameWitness P043RotationPhysicalCutoff

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

private theorem zero_jet_value {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r k : ℕ} (Γ : X → X →L[ℝ] X →L[ℝ] X) (B : X → X →L[ℝ] V →L[ℝ] V)
    (f : X → ContinuousMultilinearMap ℝ (fun _ : Fin r => X) V) (e : Fin k → X) (z : X) :
    jetEnergy Γ B f 0 e z = coefficientEnergy e (f z) := by
  simp only [jetEnergy, Nat.zero_add, Finset.sum_range_one]
  rfl

private theorem coefficients_at_scale {X V W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {r k : ℕ}
    (e : Fin k → X) (L : V ≃ₗᵢ[ℝ] W)
    (a b : ContinuousMultilinearMap ℝ (fun _ : Fin r => X) V) (c : ℝ)
    (h : ∀ v, L (a v) = c • L (b v)) :
    coefficientEnergy e a = c ^ 2 * coefficientEnergy e b := by
  simp only [coefficientEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  let args := fun j => e (p j)
  calc
    ‖a args‖ ^ 2 = ‖L (a args)‖ ^ 2 := congrArg (fun q : ℝ => q ^ 2) (L.norm_map _).symm
    _ = c ^ 2 * ‖b args‖ ^ 2 := by
      rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, L.norm_map]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "J" => Normalized809Index x d n S
local notation "J0" => P026NoncapBundle.Index x d n S
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "D29" j => P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (selectedCoefficients x d S hS hAb anchor hn (D7 j))
local notation "f" => fC x d n S hn anchor w.B
local notation "fOriginal" => fA x d n S hn anchor w.B
local notation "Dom" j => (normalized809Family x d n S hn w.Q.D7.charts.beta j).domain
local notation "Proj" j => (normalized809Family x d n S hn w.Q.D7.charts.beta j).projection


section ChartRead
variable (r : ℕ)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (a : OriginalCore S r R)
  (s : Normalized809Index x d n S → E4 → NativeOrdered 4 r AdjointModel)
  (hsm : ∀ i, ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀ {i j} (A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z ∈ A.base.source → ∀ v : Fin r → E4,
      s j (A.base z) (fun k => fderiv ℝ A.base z (v k)) =
        (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))

private theorem zero_jet_at_scale {X V W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {r k : ℕ}
    (Γ : X → X →L[ℝ] X →L[ℝ] X) (B : X → X →L[ℝ] V →L[ℝ] V)
    (e : Fin k → X) (L : V ≃ₗᵢ[ℝ] W)
    (a b : X → ContinuousMultilinearMap ℝ (fun _ : Fin r => X) V) (z : X) (c : ℝ)
    (h : ∀ v, L (a z v) = c • L (b z v)) :
    jetEnergy Γ B a 0 e z = c ^ 2 * jetEnergy Γ B b 0 e z :=
  (zero_jet_value Γ B a e z).trans ((coefficients_at_scale e L (a z) (b z) c h).trans
    (congrArg (fun t : ℝ => c ^ 2 * t) (zero_jet_value Γ B b e z).symm))

-- Keep the receiving atlas and the added atlas explicit at the jet conversion.
-- The transport depends on the added chart, independently of the noncap tensor.
private def retained_chart_jet
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z ∈ w.Q.D7.native.domain i)
    (j : J0) (y : E4)
    (hy : y ∈ (D7 (.inr (.inr j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hp : w.Q.D7.native.projection i z =
      (D7 (.inr (.inr j))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) :=
  let jj : J := .inr (.inr j)
  let hJet := nativeJetEnergy_eq_jetEnergy
    (D01NativeCore.originalCoefficients (D7 jj).native (D8 jj).metric (FA jj)
      (selectedCoefficients x d S hS hAb anchor hn (D7 jj))) (D8 jj).metric
    (P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj)
    0 (0 : Fin (w.Q.D7.charts.finite.size + 1)) y
  let hAdded := P043GlobalAddedChartEnergy.energy_at_added x d n S hn anchor w hS hAb pos hR
    r s hsm hcov jj 0 i z y hz hy hp
  hAdded.trans hJet

private def retained_raw_jet
    (j : J0) (y : E4)
    (hy : y ∈ (D7 (.inr (.inr j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
  let jj : J := .inr (.inr j)
  let i0 : Fin (w.Q.D7.charts.finite.size + 1) := 0
  P043GlobalNoncapMultiplier.raw_energy x d n S hS hAb anchor hn (D7 jj)
    R a w.Q.g (D8 jj) (D28 jj).model (D31 jj) i0 j rfl 0 y hy

private def retained_scale_jet
    (j : J0) (y : E4)
    (hy : y ∈ (D7 (.inr (.inr j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hread : ∀ v : Fin r → E4, s (.inr (.inr j)) y v =
      (f) ((Proj (.inr (.inr j))) y) • P043RotationNoncap.ordered x d n S R a j y v) :=
  let jj : J := .inr (.inr j)
  let i0 : Fin (w.Q.D7.charts.finite.size + 1) := 0
  let Fibre := (FA jj) i0
  let nF : NormedAddCommGroup Fibre := selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) i0
  let sF : NormedSpace ℝ Fibre := (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) i0).toNormedSpace
  let c := (f) ((Proj (.inr (.inr j))) y)
  let raw :=
    P043GlobalNoncapMultiplier.raw x d n S hS hAb anchor hn (D7 jj) R a i0 j
  let added := P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR
    r s hsm hcov jj
  let field := added.val i0
  let coord :=
    selectedCoordinates x d n S hS hAb anchor hn (D7 jj) i0
  let frame := Geometry.GG37.nativeMetricFrame (D7 jj).native (D8 jj).metric i0 y
  let coeff := (CA jj)
  let Γ : E4 → E4 →L[ℝ] E4 →L[ℝ] E4 := coeff.christoffel i0
  let B : E4 → E4 →L[ℝ] Fibre →L[ℝ] Fibre := coeff.coefficient i0
  zero_jet_at_scale (X := E4) (V := Fibre) (W := AdjointModel) (r := r) (k := 4)
    Γ B frame coord field raw y c (fun v =>
      let hAddedRead := P043GlobalAddedChartEnergy.added_core_value x d n S hn anchor w hS hAb pos hR
        r s hsm hcov jj y hy v
      let hRawRead := P043GlobalNoncapMultiplier.raw_read x d n S hS hAb anchor hn
        (D7 jj) R a i0 j y v
      let hScaled := congrArg (fun t : AdjointModel => c • t) hRawRead.symm
      hAddedRead.trans ((hread v).trans hScaled))

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 650000 in
private theorem retained_mass_chart
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z ∈ w.Q.D7.native.domain i)
    (j : J0) (y : E4)
    (hy : y ∈ (D7 (.inr (.inr j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hp : w.Q.D7.native.projection i z =
      (D7 (.inr (.inr j))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y)
    (hread : ∀ v : Fin r → E4, s (.inr (.inr j)) y v =
      (f) ((Proj (.inr (.inr j))) y) • P043RotationNoncap.ordered x d n S R a j y v) :
    nativeJetEnergy C0 w.Q.D8.metric
      (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov) 0 i z =
      ((f) ((Proj (.inr (.inr j))) y)) ^ 2 *
        P043OriginalEnergyReadback.energy S hS R 0 a (P043GlobalNoncapMultiplier.originalPoint x d n S j y) := by
  have hChart := retained_chart_jet x d n S hS hAb pos anchor hn w hR
    r s hsm (@hcov) i z hz j y hy hp
  have hScale := retained_scale_jet x d n S hS hAb pos anchor hn w hR
    r R a s hsm (@hcov) j y hy hread
  have hRaw := retained_raw_jet x d n S hS hAb pos anchor hn w hR r R a j y hy
  have hWeighted := congrArg (fun e : ℝ => ((f) ((Proj (.inr (.inr j))) y)) ^ 2 * e) hRaw
  p053_kernel_application (hChart.trans (hScale.trans hWeighted)) []

end ChartRead

variable {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "forwardAt" a => P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1 a
local notation "dataAt" a => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR (forwardAt a)
local notation "g" => retainedOriginalAmbientPoint x d S.completion w.B.gamma
local notation "inc" => retainedOriginalInclusion x d S.completion w.B.gamma


private theorem retained_full_read (a : OriginalCore S 1 R1) (j : J0) (y : E4)
    (hy : y ∈ Dom (.inr (.inr j))) (v : Fin 1 → E4) :
    (dataAt a).value (.inr (.inr j)) y v =
      (f) ((Proj (.inr (.inr j))) y) • P043RotationNoncap.ordered x d n S R1 a j y v := by
  let jj : AllRetainedIndex x d n S := ⟨.inr (.inr j), ⟨j, rfl⟩⟩
  let src := P043RotationCompactOriginal.source x d n S hn anchor w hS hAb pos hR R1 a
  have hdom := P043RotationCanonicalSection.sourceDomain_own
    (index := allRetainedIndex x d n S) w.Q.D7.charts w.Q.g w.Q.D5 jj y hy
  have hc := P043RotationCanonicalSection.one_on_source src jj y hdom
  have hcAt := congrArg (fun L : E4 →L[ℝ] AdjointModel => L (v 0)) hc
  have hsrc := P043RotationOriginalSource.sourceSection_one x d n S hn anchor w hS hAb pos hR R1 a jj y (v 0)
  have hj : P043RotationOriginalSource.noncapIndex x d n S jj = j :=
    P043RotationOriginalSource.noncapIndex_mk x d n S j
  have hv : (fun _ : Fin 1 => v 0) = v := by
    funext k
    exact congrArg v (Subsingleton.elim 0 k)
  let native := fun j : J0 => P043RotationNoncap.ordered x d n S R1 a j y
  have hIndex := congrArg (fun l => native l (fun _ => v 0)) hj
  have hInput := congrArg (fun a : Fin 1 → E4 => native j a) hv
  have hUnweighted :
      P037OriginalSourceSections.canonicalOne src (.inr (.inr j)) y (v 0) = native j v := by
    k036_done hcAt.trans (hsrc.trans (hIndex.trans hInput))
  have hRead := P043RotationCompactReadbacks.original_full_data x d n S hS hAb anchor hn w pos hR
    R1 a (.inr (.inr j)) y hy v
  have hScaled := congrArg (fun b : AdjointModel => (f) ((Proj (.inr (.inr j))) y) • b) hUnweighted
  k036_done hRead.trans hScaled


set_option maxHeartbeats 7500000 in
theorem retained_point_read (a : OriginalCore S 1 R1)
    (p : retainedOriginalOpen x d S.completion w.B.gamma) :
    P043GlobalOrderedChannelEnergy.energy (CC) 1 0 (forwardAt a) ((inc) p) =
      ((fOriginal) ((g) p)) ^ 2 * P043OriginalEnergyReadback.energy S hS R1 0 a ((g) p) := by
  let t := dataAt a
  let cov := fun {u l : J} (A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta u l) z hz v =>
    t.covariant A z hz v
  let base := P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR
    1 t.value t.smooth (@cov)
  have hBase : base = forwardAt a := by
    p053_kernel_application (P043GlobalOriginalInverseBound.full_baseCore_eq
      x d n S hn anchor w hS hAb pos hR (forwardAt a)) []
  have hRet := P043GlobalRetainedColumnGeometry.retained_cover x d n S hn anchor w p
  let j := Classical.choose hRet
  have hPoint := Classical.choose_spec hRet
  let y := Classical.choose hPoint
  have hData := Classical.choose_spec hPoint
  have hy := hData.1
  have hp := hData.2
  have hCover := w.Q.D7.native.covers ((inc) p)
  let i := Classical.choose hCover
  have hPos := Classical.choose_spec hCover
  let z := Classical.choose hPos
  have hCoord := Classical.choose_spec hPos
  have hz := hCoord.1
  have hiz := hCoord.2
  let E := P043GlobalOrderedChannelEnergy.energy (CC) 1 0
  have hBaseEnergy := (congrArg (fun b : P043GlobalOrderedChannelEnergy.Core (CC) 1 =>
    E b ((inc) p)) hBase).symm
  have hEnergy := (congrArg (E base) hiz).symm.trans
    (P043GlobalOrderedChannelEnergy.energy_read (CC) 1 0 base i z hz)
  have hRead := retained_full_read x d n S hS hAb pos anchor hn w hR R1 a j y hy
  have hChart :
      nativeJetEnergy (CC).connection (CC).metric base 0 i z =
        ((f) ((Proj (.inr (.inr j))) y)) ^ 2 *
          P043OriginalEnergyReadback.energy S hS R1 0 a
            (P043GlobalNoncapMultiplier.originalPoint x d n S j y) := by
    p053_kernel_application (retained_mass_chart x d n S hS hAb pos anchor hn w hR
      1 R1 a t.value t.smooth (@cov) i z hz j y) [hy, hiz.trans hp.symm, hRead]
  have hOriginalPoint := P043GlobalRetainedColumnGeometry.original_point_read x d n S hn
    w.Q.D7.charts.beta j y hy p.val hp
  have hCut := (congrArg (f) hp).trans (original_f_read x d n S hn anchor w.B p.val).symm
  have hRhs := congrArg₂ (fun c e : ℝ => c ^ 2 * e) hCut
    (congrArg (P043OriginalEnergyReadback.energy S hS R1 0 a) hOriginalPoint)
  p053_kernel_application (hBaseEnergy.trans (hEnergy.trans (hChart.trans hRhs))) []

#print axioms retained_point_read

end Knot036.Neck
end
