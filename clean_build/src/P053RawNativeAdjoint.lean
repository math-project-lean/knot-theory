import P053RawAdjointAverage
import P053RawPacketInjectivity
import P053E27Core
import I13OriginalWeightReadback

/-! Generic native adjoint/reconstruction proof. The original native
connection, true deck transport, I06 frame/density maps and the I07
coefficient identity are parameters. No weak graph, regularity gain,
compactness or packet/operator commutation is assumed. Actual geometric
specializations must supply the literal existing I06/I07/G02 values. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option maxErrors 12
open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets P038Geometry P038NativePacket
open NativePositiveWeights NativeSobolevCompletion NativeExteriorCompletion
open NativeEuclideanL2 NativeFiniteFourier P038.Cutoffs P038.SignedFourier

namespace P053.RawNativeAdjoint
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M)
  (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (metric : NativeMetricData A)
  (C : ∀ i, A.Model → A.Model →L[ℝ] F i →L[ℝ] F i)
  (R0 : NativeOrderedTensorData A F B 0)
  (Ra : NativeAlternatingTensorData A F B 2)
  (R1 : NativeOrderedTensorData A F B 1) (H : NativeHodgeTwoData A F)
  (hCs : ∀ i, ContDiffOn ℝ ∞ (C i) (A.domain i))
  (hCa : ∀ (a : A.Arrow) (z : A.Model), z ∈ A.arrowDomain a →
    ∀ w v, B.transition a z (C (A.sourceChart a) z w v) =
      fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) z w v +
        C (A.targetChart a) (A.arrow a z) (A.derivative a z w) (B.transition a z v))
  (hCd : ∀ (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model), z ∈ A.domain i →
    ∀ w v, B.deck i k (C i z w v) =
      C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v))
  (R2 : NativeOrderedTensorData A F B 2)
local instance : AddCommGroup (ActualNativeCores.Source A F B R1) := by
  letI (i : A.Chart) : AddCommGroup (NativeOrdered A.dimension 1 (F i)) :=
    (inferInstance : NormedAddCommGroup (NativeOrdered A.dimension 1 (F i))).toAddCommGroup
  exact Submodule.addCommGroup _
local instance : AddCommGroup (ActualNativeCores.Scalar A F B R0) :=
  P038.StageInstances.scalarCoreAddGroup R0
local instance : AddCommGroup (ActualNativeCores.SelfDual A F B Ra H) :=
  P038.StageInstances.selfDualAddGroup Ra H
local instance : AddCommGroup (ActualNativeCores.Target A F B Ra H R0) := inferInstance
local instance (i : A.Chart) (K : Set A.Model) : AddCommGroup (P038.RawChartCore.Stage R1 i K) :=
  P038.StageInstances.orderedAddGroup R1 i K
local instance (i : A.Chart) (K : Set A.Model) : Module ℝ (P038.RawChartCore.Stage R1 i K) :=
  P038.StageInstances.orderedModule R1 i K
local instance (i : A.Chart) (K : Set A.Model) : AddCommGroup (P038.TargetChartCore.Stage R0 Ra R2 H i K) :=
  P038.StageInstances.targetAddGroup R0 Ra R2 H i K
local instance (i : A.Chart) (K : Set A.Model) : Module ℝ (P038.TargetChartCore.Stage R0 Ra R2 H i K) :=
  P038.StageInstances.targetModule R0 Ra R2 H i K

/-- The literal I05 positive-weight core equivalences conjugate the actual
native adjoint, in the required φ P† φ⁻¹ direction. -/
def weightedCoreAdjoint (w : BaseWeight A) : (ActualNativeCores.Target A F B Ra H R0) →ₗ[ℝ] (ActualNativeCores.Source A F B R1) :=
  (coreEquiv (R1).toNativeLinearTransport w).toLinearMap.comp
    ((P053.RawDeckConnection.coreAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd).comp
      (targetEquiv R0 Ra H w).symm.toLinearMap)

theorem weightedCoreAdjoint_readback (w : BaseWeight A) (a : (ActualNativeCores.Target A F B Ra H R0))
    (j : (A).Chart) (z : A.Model) (hz : z ∈ (A).domain j) :
    (weightedCoreAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd w a).val j z =
      w.val ((A).projection j z) • nativeNormalizedAdjoint metric (P053.DeckConnection.actualConnection A F metric C) j
        (fun y : A.Model => (w.val ((A).projection j y))⁻¹ •
          ((a.1.val j y) Fin.elim0,a.2.val.val j y)) z := by
  let a₀ : (ActualNativeCores.Target A F B Ra H R0) := (targetEquiv R0 Ra H w).symm a
  let b₀ : (ActualNativeCores.Source A F B R1) := P053.RawDeckConnection.coreAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd a₀
  have houter : (coreEquiv (R1).toNativeLinearTransport w b₀).val j z =
      w.val ((A).projection j z) • b₀.val j z :=
    I13OriginalWeightReadback.core_pointwise (R1).toNativeLinearTransport w b₀ j z
  have hpair :
      (fun y : A.Model => ((a₀.1.val j y) Fin.elim0,a₀.2.val.val j y)) =
      (fun y : A.Model => (w.val ((A).projection j y))⁻¹ •
        ((a.1.val j y) Fin.elim0,a.2.val.val j y)) := by
    funext y
    have h₀ := I13OriginalWeightReadback.core_reciprocal_pointwise
      (R0).toNativeLinearTransport w a.1 j y
    have h₂ := I13OriginalWeightReadback.core_reciprocal_pointwise
      (Ra).toNativeLinearTransport w a.2.val j y
    change
      ((((coreEquiv (R0).toNativeLinearTransport w).symm a.1).val j y) Fin.elim0,
        ((coreEquiv (Ra).toNativeLinearTransport w).symm a.2.val).val j y) =
      ((w.val ((A).projection j y))⁻¹ • (a.1.val j y) Fin.elim0,
        (w.val ((A).projection j y))⁻¹ • a.2.val.val j y)
    apply Prod.ext
    · first
      | exact congrArg (fun T : NativeOrdered A.dimension 0 (F j) => T Fin.elim0) h₀
      | rfl
    · exact h₂
  have hinner := P053.RawDeckConnection.coreAdjoint_readback
    A F B metric C R0 Ra R1 H hCs hCa hCd a₀ j z hz
  have hfield := congrArg
    (fun f : A.Model → (F j × NativeAlternating A.dimension 2 (F j)) =>
      nativeNormalizedAdjoint metric (P053.DeckConnection.actualConnection A F metric C) j f z) hpair
  change (coreEquiv (R1).toNativeLinearTransport w b₀).val j z = _
  exact houter.trans
    (congrArg (fun t : NativeOrdered A.dimension 1 (F j) => w.val ((A).projection j z) • t)
      (hinner.trans hfield))


/-- For the opposite primal convention φ P φ⁻¹, the literal reciprocal
weight gives its correct adjoint φ⁻¹ P† φ. No sign/direction identification
is silently made between these two original conjugation conventions. -/
theorem reciprocalCoreAdjoint_readback (φ : BaseWeight A) (a : (ActualNativeCores.Target A F B Ra H R0))
    (j : (A).Chart) (z : A.Model) (hz : z ∈ (A).domain j) :
    (weightedCoreAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd
      (reciprocal φ) a).val j z =
      (φ.val ((A).projection j z))⁻¹ • nativeNormalizedAdjoint metric (P053.DeckConnection.actualConnection A F metric C) j
        (fun y : A.Model => φ.val ((A).projection j y) •
          ((a.1.val j y) Fin.elim0,a.2.val.val j y)) z := by
  rw [weightedCoreAdjoint_readback A F B metric C R0 Ra R1 H hCs hCa hCd
    (reciprocal φ) a j z hz]
  change (φ.val ((A).projection j z))⁻¹ • nativeNormalizedAdjoint metric (P053.DeckConnection.actualConnection A F metric C) j
    (fun y : A.Model => ((φ.val ((A).projection j y))⁻¹)⁻¹ •
      ((a.1.val j y) Fin.elim0,a.2.val.val j y)) z = _
  simp only [inv_inv]

/-- I05 multiplication preserves this exact original source stage. -/
def sourceWeightStage (w : BaseWeight A) (j : (A).Chart) (L : Set A.Model) :
    P038.RawChartCore.Stage R1 j L →ₗ[ℝ]
      P038.RawChartCore.Stage R1 j L where
  toFun a := ⟨coreEquiv (R1).toNativeLinearTransport w a.val,by
    constructor
    · intro z hz
      change w.val ((A).projection j z) • a.val.val j z = 0
      rw [a.property.1 z hz,smul_zero]
    · intro k z hz hp
      change w.val ((A).projection k z) • a.val.val k z = 0
      rw [a.property.2 k z hz hp,smul_zero]⟩
  map_add' a b := Subtype.ext ((coreEquiv (R1).toNativeLinearTransport w).map_add a.val b.val)
  map_smul' r a := Subtype.ext ((coreEquiv (R1).toNativeLinearTransport w).map_smul r a.val)

/-- Both genuine target slots retain their original stage and Hodge witness. -/
def targetWeightStage (w : BaseWeight A) (j : (A).Chart) (L : Set A.Model) :
    P038.TargetChartCore.Stage R0 Ra R2 H j L →ₗ[ℝ]
      P038.TargetChartCore.Stage R0 Ra R2 H j L where
  toFun a := ⟨targetEquiv R0 Ra H w a.val,by
    constructor
    · constructor
      · intro z hz
        change w.val ((A).projection j z) • a.val.1.val j z = 0
        rw [a.property.1.1 z hz,smul_zero]
      · intro k z hz hp
        change w.val ((A).projection k z) • a.val.1.val k z = 0
        rw [a.property.1.2 k z hz hp,smul_zero]
    · constructor
      · intro z hz
        ext v
        change w.val ((A).projection j z) • a.val.2.val.val j z v = 0
        have he := congrArg (fun T : NativeOrdered A.dimension 2 (F j) => T v) (a.property.2.1 z hz)
        change a.val.2.val.val j z v = 0 at he
        rw [he,smul_zero]
      · intro k z hz hp
        ext v
        change w.val ((A).projection k z) • a.val.2.val.val k z v = 0
        have he := congrArg (fun T : NativeOrdered A.dimension 2 (F k) => T v) (a.property.2.2 k z hz hp)
        change a.val.2.val.val k z v = 0 at he
        rw [he,smul_zero]⟩
  map_add' a b := Subtype.ext ((targetEquiv R0 Ra H w).map_add a.val b.val)
  map_smul' r a := Subtype.ext ((targetEquiv R0 Ra H w).map_smul r a.val)

def weightedStageAdjoint (w : BaseWeight A) (j : (A).Chart) (L : Set A.Model)
    (hL : IsCompact L) (hLU : L ⊆ (A).domain j) :
    P038.TargetChartCore.Stage R0 Ra R2 H j L →ₗ[ℝ]
      P038.RawChartCore.Stage R1 j L :=
  (sourceWeightStage A F B R1 w j L).comp
    ((P053.RawDeckConnection.stageAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd R2 j L hL hLU).comp
      (targetWeightStage A F B R0 Ra H R2 (reciprocal w) j L))

@[simp] theorem weightedStageAdjoint_val (w : BaseWeight A)
    (j : (A).Chart) (L : Set A.Model) (hL : IsCompact L) (hLU : L ⊆ (A).domain j)
    (a : P038.TargetChartCore.Stage R0 Ra R2 H j L) :
    (weightedStageAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd R2 w j L hL hLU a).val =
      weightedCoreAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd w a.val := rfl


section LocalCoefficients
variable {A0 : NativeAtlasData M} {i0 : A0.Chart} {K0 : Set A0.Model} {r : ℕ}
  (c0 : NestedCutoffs A0 i0 K0)
  (LC : Fin A0.dimension → A0.Model → P046.Composition.RealMat r)
  (hLC : ∀ j, ContDiffOn ℝ ∞ (LC j) (A0.domain i0))
  (LZ : A0.Model → P046.Composition.RealMat r)
  (hLZ : ContDiffOn ℝ ∞ LZ (A0.domain i0))

def testOp : P046.SignedTests.Test A0.dimension r →L[ℝ] P046.SignedTests.Test A0.dimension r :=
  P053.TestComposition.strong (P046.CutoffWeak.outerLeading c0 LC hLC)
    (P046.CutoffWeak.outerZero c0 LZ hLZ)

theorem testOp_support (f : P046.SignedTests.Test A0.dimension r) :
    tsupport (testOp c0 LC hLC LZ hLZ f : A0.Model → NativeE r) ⊆ tsupport (f : A0.Model → NativeE r) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hnz
  have hv : f z = 0 := image_eq_zero_of_notMem_tsupport hnz
  have hd : fderiv ℝ (f : A0.Model → NativeE r) z = 0 := fderiv_of_notMem_tsupport ℝ hnz
  apply hz
  rw [testOp,P053.TestComposition.strong_apply]
  simp only [P046.LocalTranspose.differential,hd,hv,zero_apply,map_zero,Finset.sum_const_zero,add_zero]

theorem testOp_on_supported (f : P046.SignedTests.Test A0.dimension r)
    (hf : tsupport (f : A0.Model → NativeE r) ⊆ c0.outer.plateau) (z : A0.Model) :
    testOp c0 LC hLC LZ hLZ f z = P046.Composition.realDifferential LC LZ f z := by
  by_cases hz : z ∈ tsupport (f : A0.Model → NativeE r)
  · rw [testOp,P053.TestComposition.strong_apply]
    simp only [P046.LocalTranspose.differential,P046.CutoffWeak.outerLeading,
      P046.CutoffWeak.outerZero,P046.LocalTranspose.cutoffMatrixCoefficient,
      P046.LocalTranspose.cutoffCoefficient_on_plateau _ _ _ z (hf hz),
      P046.LocalTranspose.realMatrixAction_apply,P046.Composition.realDifferential]
  · have hv : f z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hd : fderiv ℝ (f : A0.Model → NativeE r) z = 0 := fderiv_of_notMem_tsupport ℝ hz
    have ht : testOp c0 LC hLC LZ hLZ f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (testOp_support c0 LC hLC LZ hLZ f h))
    rw [ht]
    simp only [P046.Composition.realDifferential,hv,hd,zero_apply,map_zero,Finset.sum_const_zero,add_zero]

theorem outer_on_supported {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Inv : A0.Model → NativeE r →L[ℝ] E) (f : P046.SignedTests.Test A0.dimension r)
    (hf : tsupport (f : A0.Model → NativeE r) ⊆ c0.outer.plateau) (z : A0.Model) :
    c0.outer.value z • Inv z (f z) = Inv z (f z) := by
  by_cases hz : z ∈ tsupport (f : A0.Model → NativeE r)
  · rw [c0.outer.one z (hf hz),one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hz,map_zero,smul_zero]
end LocalCoefficients

section Reconstruction
variable
  (hLift : ∀ i j x y, x ∈ A.domain i → y ∈ A.domain j →
    A.projection i x = A.projection j y →
      ∃ a, A.sourceChart a = i ∧ A.targetChart a = j ∧
        x ∈ A.arrowDomain a ∧ A.arrow a x = y)
  {i : A.Chart} {K : Set A.Model} {r : ℕ} (c : NestedCutoffs A i K) (w : BaseWeight A)
  (LC : Fin A.dimension → A.Model → P046.Composition.RealMat r)
  (hLC : ∀ j, ContDiffOn ℝ ∞ (LC j) (A.domain i))
  (LZ : A.Model → P046.Composition.RealMat r)
  (hLZ : ContDiffOn ℝ ∞ LZ (A.domain i))
  (source : A.Model → NativeOrdered A.dimension 1 (F i) →L[ℝ] NativeE r)
  (sourceInverse : A.Model → NativeE r →L[ℝ] NativeOrdered A.dimension 1 (F i))
  (targetInverse : A.Model → NativeE r →L[ℝ] (F i × NativeAlternating A.dimension 2 (F i)))
  (packetInverse : A.Model → NativeE r →L[ℝ] P038.TargetCoefficientEnergy.Fibre A.dimension (F i))
  (source_inverse : ∀ z ∈ A.domain i, ∀ v, sourceInverse z (source z v) = v)
  (packet_inverse : ∀ z v, P053.DeckReconstruction.pairRead A F i (packetInverse z v) = targetInverse z v)
  (packet_smooth : ContDiffOn ℝ ∞ packetInverse (A.domain i))
  /- This is the literal I07 first-order coefficient formula in the supplied
  I06 frame/density maps, before any weak equation or reconstruction. -/
  (coefficient_readback : ∀ (f : P046.SignedTests.Test A.dimension r) z, z ∈ A.domain i →
    source z (w.val (A.projection i z) • nativeNormalizedAdjoint metric (P053.DeckConnection.actualConnection A F metric C) i
      (fun y => (w.val (A.projection i y))⁻¹ • targetInverse y (f y)) z) =
      P046.Composition.realDifferential LC LZ f z)


include hLC hLZ source_inverse packet_inverse coefficient_readback in
theorem weighted_inverse_packet (f : P046.SignedTests.Test A.dimension r)
    (hf : tsupport (f : A.Model → NativeE r) ⊆ c.outer.plateau)
    (z : A.Model) (hz : z ∈ A.domain i) :
    w.val (A.projection i z) • nativeNormalizedAdjoint metric (P053.DeckConnection.actualConnection A F metric C) i
      (fun y => (w.val (A.projection i y))⁻¹ • P053.DeckReconstruction.pairRead A F i
        (c.outer.value y • packetInverse y (f y))) z =
      c.outer.value z • sourceInverse z ((testOp c LC hLC LZ hLZ) f z) := by
  have hfield : (fun y => (w.val (A.projection i y))⁻¹ • P053.DeckReconstruction.pairRead A F i
      (c.outer.value y • packetInverse y (f y))) =
      (fun y => (w.val (A.projection i y))⁻¹ • targetInverse y (f y)) := by
    funext y
    rw [map_smul,packet_inverse,outer_on_supported c targetInverse f hf y]
  rw [hfield,outer_on_supported c sourceInverse ((testOp c LC hLC LZ hLZ) f) ((testOp_support c LC hLC LZ hLZ f).trans hf) z]
  have hp := congrArg (sourceInverse z) (coefficient_readback f z hz)
  exact (source_inverse z hz _).symm.trans
    (hp.trans (congrArg (sourceInverse z) (testOp_on_supported c LC hLC LZ hLZ f hf z).symm))

variable
  (sourceReconstruct : P046.SignedTests.Test A.dimension r → P038.RawChartCore.Stage R1 i c.outer.carrier)
  (targetReconstruct : P046.SignedTests.Test A.dimension r → P038.TargetChartCore.Stage R0 Ra R2 H i c.outer.carrier)
  (source_readback : ∀ f, (sourceReconstruct f).val.val i =
    average A (fun j => NativeOrdered A.dimension 1 (F j)) R1.toNativeLinearTransport i (fun z => c.outer.value z • sourceInverse z (f z)))
  (target_readback : ∀ f, (fun z => (((targetReconstruct f).val.1.val i z) Fin.elim0,
    (targetReconstruct f).val.2.val.val i z)) =
      (fun z => P053.DeckReconstruction.pairRead A F i
        (average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (F j)) (P038.NativeProductTransport.transport A (fun j => NativeOrdered A.dimension 0 (F j)) (fun j => NativeAlternating A.dimension 2 (F j)) R0.toNativeLinearTransport Ra.toNativeLinearTransport) i (fun y => c.outer.value y • packetInverse y (f y)) z)))

include A F B metric C R0 Ra R1 R2 H hCs hCa hCd
  LC hLC LZ hLZ w c source sourceInverse targetInverse packetInverse
  hLift source_inverse packet_inverse packet_smooth coefficient_readback
  source_readback target_readback

/-- Exact weighted native adjoint of the actual inverse-frame/deck packet.
The conclusion is an equality of the original smooth cores, so every
positive completion and every negative physical dual can consume it. -/
theorem weighted_reconstruction (g : P046.SignedTests.Test A.dimension r) :
    weightedCoreAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd w
      (targetReconstruct (c.inner.cutoffTest r g)).val =
      (sourceReconstruct ((testOp c LC hLC LZ hLZ) (c.inner.cutoffTest r g))).val := by
  let f := c.inner.cutoffTest r g
  let t := targetReconstruct f
  let s := sourceReconstruct ((testOp c LC hLC LZ hLZ) f)
  let a := weightedStageAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd R2
    w i c.outer.carrier c.outer.compact_carrier c.outer.carrier_subset t
  let packet := fun y : A.Model => c.outer.value y • packetInverse y (f y)
  have hp : ContDiffOn ℝ ∞ packet (A.domain i) :=
    c.outer.smooth.contDiffOn.smul (packet_smooth.clm_apply f.smooth'.contDiffOn)
  have hf : tsupport (f : A.Model → NativeE r) ⊆ c.outer.plateau := P053.E26.inner_test_support c r g
  have hown : a.val.val i = s.val.val i := by
    funext z
    by_cases hz : z ∈ A.domain i
    · have hs := congrArg (fun v : (ActualNativeCores.Source A F B R1) => v.val i z)
        (weightedStageAdjoint_val A F B metric C R0 Ra R1 H hCs hCa hCd R2
          w i c.outer.carrier c.outer.compact_carrier c.outer.carrier_subset t)
      have hc := weightedCoreAdjoint_readback A F B metric C R0 Ra R1 H hCs hCa hCd w t.val i z hz
      have ht := congrArg (fun v : A.Model → F i × NativeAlternating A.dimension 2 (F i) =>
        w.val (A.projection i z) • nativeNormalizedAdjoint metric (P053.DeckConnection.actualConnection A F metric C) i
          (fun y => (w.val (A.projection i y))⁻¹ • v y) z) (target_readback f)
      have ha := P053.RawDeckReconstruction.weighted_adjoint_average A F B metric C R0 Ra R1
        (P053.RawDeckTransport.ordered A F B 0 R0)
        (P053.RawDeckTransport.alternatingTwo A F B Ra)
        (P053.RawDeckTransport.ordered A F B 1 R1) i z hz (fun y => w.val (A.projection i y)) (w.smooth i)
        (fun y _ => (w.pos (A.projection i y)).ne')
        (fun k y hy => congrArg w.val (A.deck_projection i k y hy)) packet hp
        (fun k => hCd i k z hz)
      have he := P053.DeckReconstruction.average_congr_on_domain A (fun j => NativeOrdered A.dimension 1 (F j)) R1.toNativeLinearTransport i
        (fun y => w.val (A.projection i y) • nativeNormalizedAdjoint metric (P053.DeckConnection.actualConnection A F metric C) i
          (fun q => (w.val (A.projection i q))⁻¹ • P053.DeckReconstruction.pairRead A F i (packet q)) y)
        (fun y => c.outer.value y • sourceInverse y ((testOp c LC hLC LZ hLZ) f y))
        (fun y hy => weighted_inverse_packet A F metric C c w LC hLC LZ hLZ
          source sourceInverse targetInverse packetInverse source_inverse packet_inverse coefficient_readback f hf y hy)
      exact hs.trans (hc.trans (ht.trans (ha.trans ((congrFun he z).trans (congrFun (source_readback ((testOp c LC hLC LZ hLZ) f)) z).symm))))
    · exact (a.val.property.2.2.2 i z hz).trans (s.val.property.2.2.2 i z hz).symm
  have hs : a = s :=
    (P053.RawPacket.packetRestriction_injective A (fun j => NativeOrdered A.dimension 1 (F j)) R1.toNativeLinearTransport hLift
      i c.outer.carrier c.outer.compact_carrier c.outer.carrier_subset) (Subtype.ext hown)
  exact congrArg Subtype.val hs

section FullPhysicalGraph
variable {Source Target : Type*}
  (sourcePair : Source → (ActualNativeCores.Source A F B R1) → ℝ) (targetPair : Target → (ActualNativeCores.Target A F B Ra H R0) → ℝ)
  (s : ℤ) (localizeSource : Source → Chart A.dimension r s)
  (localizeTarget : Target → Chart A.dimension r s)
  (source_duality : ∀ u f, P046.SignedTests.distribution A.dimension r s (localizeSource u) f =
    sourcePair u (sourceReconstruct f).val)
  (target_duality : ∀ u f, P046.SignedTests.distribution A.dimension r s (localizeTarget u) f =
    targetPair u (targetReconstruct f).val)

include source_duality target_duality in
/-- The full physical graph on every original genuine target core supplies
this exact E27 chart equation. The native packet identity is proved above;
it is not a premise of this receiving theorem. -/
theorem full_physical_graph_to_E27 (u : Source) (Pu : Target)
    (hPu : ∀ a : (ActualNativeCores.Target A F B Ra H R0), sourcePair u
      (weightedCoreAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd w a) = targetPair Pu a) :
    P053.E27.OriginalGraph (A:=A) (r:=r) c LC hLC LZ hLZ s
      (localizeSource u) (localizeTarget Pu) := by
  intro g
  have hr := weighted_reconstruction
    (A:=A) (F:=F) (B:=B) (metric:=metric) (C:=C)
    (R0:=R0) (Ra:=Ra) (R1:=R1) (H:=H) (hCs:=hCs) (hCa:=hCa) (hCd:=hCd) (R2:=R2)
    (hLift:=hLift)
    (c:=c) (w:=w) (LC:=LC) (hLC:=hLC) (LZ:=LZ) (hLZ:=hLZ)
    (source:=source) (sourceInverse:=sourceInverse) (targetInverse:=targetInverse)
    (packetInverse:=packetInverse) (source_inverse:=source_inverse) (packet_inverse:=packet_inverse)
    (packet_smooth:=packet_smooth) (coefficient_readback:=coefficient_readback)
    (sourceReconstruct:=sourceReconstruct) (targetReconstruct:=targetReconstruct)
    (source_readback:=source_readback) (target_readback:=target_readback) g
  exact (source_duality u ((testOp c LC hLC LZ hLZ) (c.inner.cutoffTest r g))).trans
    ((congrArg (sourcePair u) hr.symm).trans
      ((hPu _).trans (target_duality Pu (c.inner.cutoffTest r g)).symm))
end FullPhysicalGraph

#print axioms testOp
#print axioms testOp_support
#print axioms testOp_on_supported
#print axioms weighted_inverse_packet
#print axioms weightedCoreAdjoint_readback
#print axioms weighted_reconstruction
#print axioms full_physical_graph_to_E27

end Reconstruction
end P053.RawNativeAdjoint
