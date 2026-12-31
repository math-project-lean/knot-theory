import KnotHolonomy.ProofExecution20261113.OriginalBodyMixedCartanNativeGeometry
import KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
import KnotHolonomy.ProofExecution20261113.OriginalASDRawOutgoingProductReadsItsActualCurvatureContraction
import Lean
import Lean.Util.CollectAxioms
import KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
import KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Set Filter Function Bundle MeasureTheory Manifold Matrix
open scoped _root_.Topology ENNReal BigOperators Matrix Matrix.Norms.Elementwise ContDiff Manifold InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis DiagonalCutoff
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open private local_inverse_for_b2355_coordinate_itself
  from KnotHolonomy.ProofExecution20261113.OriginalBodyAxialGeometryGerms

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

universe u
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open Pro002Resume.OriginalEndColorSmoothRead Pro002Resume.OriginalEndSmoothMap
  Pro002Resume.OriginalEndJointNativeDirections
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open private same_physical_outgoing_cylinder_domination_supplies_memLp
  actual_original_smooth_adjoint_tensor_evaluation_along_native_map
  from KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

/-- On the original outgoing cylinder read the physical 0,i curvature slots of
the same smooth raw equation core. The extension below entry is zero. -/
noncomputable def actualMixedOutgoingEquationTape
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (c : CobordismPerturbations.EquationCore S)
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (r : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
    (z : ℝ × Complement (ASDGeometry.endKnot (K := K) true)) : NativeBodySliceFiber := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact if h : (1 : ℝ) < z.1 then
    let t : Completion.PositiveTime := ⟨z.1,zero_lt_one.trans h⟩
    let q := ASDGeometry.endPoint S.completion true (z.2.val,t) (off z.2 t)
    let fr := actualEndMetricFrame S true (z.2.val,t) (off z.2 t) 1
    WithLp.toLp 2 (fun i : Fin 3 =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle true q (c.val.val q ![fr 0,fr i.succ])))
    else 0

private theorem actualMixedOutgoingEquationTape_positive_literal
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (c : CobordismPerturbations.EquationCore S)
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (r : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk))
    (y : Complement (ASDGeometry.endKnot (K := K) true))
    (t : Completion.PositiveTime) (ht : 1 < t.val) (i : Fin 3) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let q := ASDGeometry.endPoint S.completion true (y.val,t) (off y t)
    let fr := actualEndMetricFrame S true (y.val,t) (off y t) 1
    actualMixedOutgoingEquationTape S c off (t.val,y) i =
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle true q (c.val.val q ![fr 0,fr i.succ])) := by
  unfold actualMixedOutgoingEquationTape
  rw [dite_eq_left ht]

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

universe u
open KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRawOutgoingProductReadsItsActualCurvatureContraction
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace

/-- The actual polarized raw-outgoing contraction and the Hilbert-colored
readout point to the very same smooth rank-two curvature increment. Its
background mixed component vanishes by the original product-reference
curvature statement. This reads the increasing positive physical axis. -/
def ExpectedOriginalRawBridgeB2790
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : MeasurableSpace M := borel M
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    let μ := patchedConeMeasure Y (ν : ℝ)
    let μprod := ((volume : Measure ℝ).restrict (Ioi (1 : ℝ))).prod μ
    let W := EuclideanSpace ℝ (Fin 3 × Fin ASDDomains.coefficientDimension)
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (t : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk)),
      ∃ (c : CobordismPerturbations.EquationCore S) (raw : ℝ × B → W),
        MemLp raw 2 μprod ∧
        (∀ (t : Completion.PositiveTime) (ht : 1 < t.val) (y : B) (i : Fin 3),
          actualMixedOutgoingEquationTape S c off (t.val,y) i = sameOriginalMixedCurvatureColor S a off t y i) ∧
        ∀ᵐ z : ℝ × B ∂μprod, ∀ (ht : (1 : ℝ) < z.1) (i : Fin 3) (α : Fin ASDDomains.coefficientDimension),
          let y : B := z.2
          let t : Completion.PositiveTime := ⟨z.1,(zero_lt_one : (0 : ℝ) < 1).trans ht⟩
          let p : UnitS3 × Completion.PositiveTime := (y.val,t)
          let hp : ASDGeometry.openEndMap (d := disk) true p ∉ range (Completion.surfaceMap disk) := off y t
          let q : ASDGeometry.Complement G := ASDGeometry.endPoint (K := K) (d := disk) G true p hp
          let fr : Fin 4 → Model 4 := actualEndMetricFrame S true p hp 1
          raw z (i,α) = CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
            ASDDomains.coefficientBasis q (c.val.val q ![fr 0,fr i.succ]) α
private theorem original_raw_curvature_supplies_same_physical_equation_core_and_its_product_readout
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S) : ExpectedOriginalRawBridgeB2790 S := by
  unfold ExpectedOriginalRawBridgeB2790
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : MeasurableSpace M := borel M
  dsimp only
  intro a off
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let Yb := ASDGeometry.endKnot (K := K) true
  let B := Complement Yb
  let muB := patchedConeMeasure Yb (ν : ℝ)
  let T := Ioi (1 : ℝ)
  let W := EuclideanSpace ℝ (Fin 3 × Fin ASDDomains.coefficientDimension)
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g S.measure Aref Dref
  have hX := AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g S.measure Aref Dref
  obtain ⟨signedR,region,readTime,_,_,_,hOpen,_,hRegion,hTime,_,_,_,_⟩ :=
    OriginalASDHasItsActualSignedPhysicalEndCoordinates.the_original_asd_has_its_actual_signed_physical_end_coordinates S
  have hs := the_same_original_raw_outgoing_product_reads_its_actual_curvature_contraction
    S hGeom hFrames region readTime hOpen hRegion hTime X hX
  obtain ⟨cyl,offAxis,frame,coord,Fref,hGeo⟩ := hs
  obtain ⟨hPoint,_,_,hFrame,_,_,_,_,_,_,_,_,_,hZero,hOps⟩ := hGeo
  obtain ⟨D,Alt,Br,CB,hRows⟩ := hOps
  obtain ⟨_,_,_,_,_,_,_,hCore,_,hCut⟩ := hRows
  let A := X 1 (S.order-1)
  let Z := X 2 (S.order-2)
  let ax := ASDDomains.ofCore E J S.atlas g S.measure Aref Dref 1 (S.order-1) a
  have hx : ax.val ∈ X 1 (S.order-1) := by
    let J₁ := ASDDomains.JetSpace S.measure 1 (S.order-1)
    let Carrier (U : Set J₁) : Prop := ax.val ∈ U
    have hM := congrArg Carrier (hX 1 (S.order-1))
    exact hM.mpr ax.property
  let xA : A := ⟨ax.val,hx⟩
  let yC : Z := Alt (D xA) + Br xA xA
  have hInput : xA.val = ASDDomains.jetMap E J S.atlas g S.measure Aref Dref 1 (S.order-1) a := rfl
  obtain ⟨c,hc,hExact⟩ := hCore a xA hInput
  have hCoreEq : yC.val = ASDDomains.jetMap E J S.atlas g S.measure Aref Dref 2 (S.order-2) c := hc
  let enc : ASDDomains.Sobolev E J S.atlas g S.measure Aref Dref 2 (S.order-2) :=
    ⟨yC.val, by rw [← hX]; exact yC.property⟩
  have hReal : ASDDomains.PhysicalRealization E J S.atlas g S.measure Aref Dref
      2 (S.order-2) (fun _ => 1) enc c.val.val := by
    unfold ASDDomains.PhysicalRealization
    have hRead := (c.val.property.2 (0 : Fin ((S.order-2)+1))).coeFn_toLp
    filter_upwards [hRead] with q hq
    simp only [one_smul]
    change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
      (fun _ => 1) c.val.val q = (yC.val.ofLp 0) q
    rw [hCoreEq]
    change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
      (fun _ => 1) c.val.val q = _
    refine (Eq.trans ?_ hq.symm)
    simp only [CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,
      CovariantSobolev.jetAt,Fin.val_zero,CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self,g] <;> rfl
  obtain ⟨hCM,hReadEmb,hJEmb,hProdVol,hJVol,hTransfer,L,C₁,_,_,_,_,hLFull,_,_⟩ :=
    hCut T isOpen_Ioi.measurableSet (Subset.rfl)
  let Time := ↥T
  let Cyl := B × Time
  let p (z : Cyl) : UnitS3 × Completion.PositiveTime :=
    let r : ℝ := z.2.val
    let hr : (1 : ℝ) < r := z.2.property
    let t : Completion.PositiveTime := ⟨r,by
      change (0 : ℝ) < r
      exact (zero_lt_one : (0 : ℝ) < 1).trans hr⟩
    (z.1.val,t)
  let Jmap (z : Cyl) : M := (cyl true z).val
  let Rmap (z : Cyl) : ℝ × B := (z.2.val,z.1)
  let raw (z : ℝ × B) : W := if ht : (1 : ℝ) < z.1 then
      L yC (Jmap (z.2,⟨z.1,ht⟩)) else 0
  have hNativeLp : MemLp (fun x : M => L yC x) 2 _ := Lp.memLp _
  have hRaw : MemLp raw 2 (((volume : Measure ℝ).restrict T).prod muB) := by
    refine ((hTransfer (fun x : M => L yC x) raw ?_).1).mp hNativeLp
    intro z hz
    have ht : (1 : ℝ) < z.2.val := z.2.property
    change raw (Rmap z) = (L yC) (Jmap z)
    dsimp only [raw,Rmap]
    rw [dite_eq_left ht] <;> rfl
  refine ⟨c,raw,hRaw,?_,?_⟩
  · intro t ht y i
    rw [actualMixedOutgoingEquationTape_positive_literal S c off y t ht i]
    unfold sameOriginalMixedCurvatureColor
    rw [hExact] <;> rfl
  · let full : ASDAdjoint.CovariantTensor E 2 :=
      (fun z : M => (Fref z).toContinuousMultilinearMap) + c.val.val
    let PAt (q : M) : Prop :=
      ∀ (hq : q ∈ region true) (i : Fin 3) (α : Fin ASDDomains.coefficientDimension),
        (L yC q) (i,α) =
          CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis q
            (full q ![frame true ⟨q,hq⟩ 0,frame true ⟨q,hq⟩ i.succ]) α
    have hAF := hLFull yC c.val.val hReal
    have hMapAE := (congrArg (fun μ : Measure M => ∀ᵐ q ∂μ, PAt q) hJVol).mpr hAF
    have hCyl := hJEmb.ae_map_iff.mp hMapAE
    rw [← hProdVol]
    apply hReadEmb.ae_map_iff.mpr
    filter_upwards [hCyl] with z hz
    intro ht i α
    let t : Completion.PositiveTime := ⟨z.2.val,zero_lt_one.trans ht⟩
    let P := (z.1.val,t)
    let q := ASDGeometry.endPoint G true P (off z.1 t)
    let fr := actualEndMetricFrame S true P (off z.1 t) 1
    have hSame : q = Jmap z := hPoint true z
    have hFr (l : Fin 4) : frame true (cyl true z) l = fr l := by
      let pp := p z
      let hp := offAxis true z
      let b := ASDGeometry.endBoundaryPoint G true pp hp
      let spatial (j : Fin 3) : Model 3 :=
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : B → UnitS3) b (patchedConeFrame Yb (ν : ℝ) 1 b j)
      let v : Fin 4 → TangentSpace Completion.ambientEndModel pp :=
        Fin.cons (0, ASDGeometry.endTimeSign true) (fun j => (spatial j,0))
      have hF : frame true (cyl true z) l = ASDGeometry.endVector G true pp hp (v l) :=
        eq_of_heq (hFrame true z l)
      have hin (j : Fin 3) : spatial j = patchedConeFrame Yb (ν : ℝ) 1 b j := by
        unfold spatial
        rw [same_original_boundary_inclusion_derivative_is_identity Yb b]
        rfl
      rw [hF]
      refine Fin.cases ?_ (fun j => ?_) l
      · rfl
      · rw [show v _ = (spatial _,0) from rfl, hin]
        rfl
    have ht0 : (1 : ℝ) < z.2.val := z.2.property
    have hVal : raw (Rmap z) = (L yC : Lp W 2 _) (Jmap z) := by
      unfold raw Rmap
      rw [dite_eq_left ht0]
    have hL := hz (cyl true z).property i α
    change raw (Rmap z) (i,α) = _
    rw [hVal]
    refine hL.trans ?_
    change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      (Jmap z) (Fref (Jmap z) ![frame true (cyl true z) 0,frame true (cyl true z) i.succ] +
        c.val.val (Jmap z) ![frame true (cyl true z) 0,frame true (cyl true z) i.succ]) α = _
    rw [hZero (cyl true z) i,zero_add,hFr 0,hFr i.succ,← hSame]

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

universe u
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open Pro002Resume.OriginalEndColorSmoothRead Pro002Resume.OriginalEndSmoothMap
  Pro002Resume.OriginalEndJointNativeDirections
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open private same_physical_outgoing_cylinder_domination_supplies_memLp
  actual_original_smooth_adjoint_tensor_evaluation_along_native_map
  from KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace

private theorem same_original_equation_core_mixed_tape_is_memLp
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (c : CobordismPerturbations.EquationCore S)
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (r : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,r) ∉ range (Completion.surfaceMap disk)) :
    MemLp (actualMixedOutgoingEquationTape S c off) 2
      (((volume : Measure ℝ).restrict (Ioi (1 : ℝ))).prod
        (patchedConeMeasure (ASDGeometry.endKnot (K := K) true) (ν : ℝ))) := by
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : MeasurableSpace M := borel M
  let Y := ASDGeometry.endKnot (K := K) true
  let B := Complement Y
  let μ := patchedConeMeasure Y (ν : ℝ)
  let σ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite _ hν
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference.val.val
  let D := S.nativeAdjoint
  let I := AdjointModelIdentification.modelIdentification.val
  let q := actualEndMap G true
  let tag (i : Fin 3) (l : Fin 2) : Fin 4 := ![0,i.succ] l
  let W (p : B × Completion.PositiveTime) (i : Fin 4) : TangentSpace (𝓡 4) (q p) :=
    ASDGeometry.endVector G true (p.1.val,p.2) (actual_boundary_cylinder_is_off_surface G true p)
      (actualBoundaryCylinderDirection true (ν : ℝ) 1 p i)
  let V (i : Fin 3) (p : B × Completion.PositiveTime) := c.val.val (q p) (fun l => W p (tag i l))
  let v (p : B × Completion.PositiveTime) : NativeBodySliceFiber :=
    WithLp.toLp 2 (fun i : Fin 3 => I (originalActualAdjointEndCoefficient E true (q p) (V i p)))
  have hcolor (i : Fin 3) : ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun p : B × Completion.PositiveTime => v p i) := by
    have hNative := actual_original_smooth_adjoint_tensor_evaluation_along_native_map
      E J Completion.ambientEndModel c.val.val c.val.property.1
      q (actualEndMap_smooth G true) (fun l p => W p (tag i l))
      (fun l => actual_end_directions_are_jointly_native_smooth G true hν.ne' 1 (tag i l))
    exact original_end_color_of_native_smooth_map Completion.ambientEndModel E J true
      q (V i) hNative (actualEndMap_lies_in_original_end_framing E true)
  have hvec : ContMDiff Completion.ambientEndModel 𝓘(ℝ,Fin 3 → SU2HilbertTrace.HilbertSU2) ∞
      (fun p : B × Completion.PositiveTime => fun i => v p i) := contMDiff_pi_space.mpr hcolor
  have hto : ContDiff ℝ ∞ (@WithLp.toLp 2 (Fin 3 → SU2HilbertTrace.HilbertSU2)) :=
    PiLp.contDiff_toLp
  have hv : ContMDiff Completion.ambientEndModel 𝓘(ℝ,NativeBodySliceFiber) ∞ v := hto.contMDiff.comp hvec
  let f := actualMixedOutgoingEquationTape S c off
  let pos (t : ℝ) : Completion.PositiveTime := ⟨max 1 t,zero_lt_one.trans_le (le_max_left 1 t)⟩
  have hp : Continuous pos := (continuous_const.max continuous_id).subtype_mk _
  have hRead (y : B) (t : Completion.PositiveTime) (ht : 1 < t.val) : f (t.val,y) = v (y,t) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => SU2HilbertTrace.HilbertSU2)).injective
    funext i
    change f (t.val,y) i = v (y,t) i
    rw [actualMixedOutgoingEquationTape_positive_literal S c off y t ht i]
    rw [original_actual_adjoint_end_coefficient_linear_full_value]
    change I (originalActualAdjointEndCoefficient E true (q (y,t))
        (c.val.val (q (y,t)) ![actualEndMetricFrame S true (y.val,t) (off y t) 1 0,
          actualEndMetricFrame S true (y.val,t) (off y t) 1 i.succ])) =
      I (originalActualAdjointEndCoefficient E true (q (y,t)) (V i (y,t)))
    apply congrArg (fun args : Fin 2 → TangentSpace (𝓡 4) (q (y,t)) =>
      I (originalActualAdjointEndCoefficient E true (q (y,t)) (c.val.val (q (y,t)) args)))
    funext l
    refine Fin.cases ?_ (fun j : Fin 1 => ?_) l
    · rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  have hExt : f =
      (Prod.fst ⁻¹' Ioi (1 : ℝ)).indicator (fun z : ℝ × B => v (z.2,pos z.1)) := by
    funext z
    by_cases hz : 1 < z.1
    · rw [indicator_of_mem (show z ∈ (Prod.fst ⁻¹' Ioi (1 : ℝ) : Set (ℝ × B)) from hz)]
      have hval : (pos z.1).val = z.1 := max_eq_right hz.le
      have h' : 1 < (pos z.1).val := by simpa only [hval] using hz
      simpa only [hval] using hRead z.2 (pos z.1) h'
    · rw [indicator_of_notMem (show z ∉ (Prod.fst ⁻¹' Ioi (1 : ℝ) : Set (ℝ × B)) from hz)]
      unfold f actualMixedOutgoingEquationTape
      rw [dite_eq_right hz]
  have hf : Measurable f := by
    rw [hExt]
    exact (hv.continuous.comp (continuous_snd.prodMk (hp.comp continuous_fst))).measurable.indicator
      (measurable_fst isOpen_Ioi.measurableSet)
  let major := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
    ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0
  have hMaj : MemLp major 2 S.measure := c.val.property.2 (0 : Fin ((S.order-2)+1))
  let row (z : ℝ × B) := if ht : (1 : ℝ) < z.1 then
    let t : Completion.PositiveTime := ⟨z.1,zero_lt_one.trans ht⟩
    major (ASDGeometry.endPoint G true (z.2.val,t) (off z.2 t))
    else 0
  apply same_physical_outgoing_cylinder_domination_supplies_memLp S hGeom off major f
    hMaj hf.aestronglyMeasurable
  intro z
  change ‖f z‖ ≤ (3 : ℝ) * ‖row z‖
  by_cases h : (1 : ℝ) < z.1
  · let t : Completion.PositiveTime := ⟨z.1,zero_lt_one.trans h⟩
    let p : UnitS3 × Completion.PositiveTime := (z.2.val,t)
    let q' := ASDGeometry.endPoint G true p (off z.2 t)
    let fr := actualEndMetricFrame S true p (off z.2 t) 1
    let Q := major q'
    let C := originalActualAdjointEndCoefficientLinear E true q'
    let T := c.val.val q'
    have hQ : Q = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
        ASDAdjoint.AdjointModel g q' ASDDomains.coefficientBasis T := by
      have hJ : CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c.val.val 0 q' =
          fun args => T args := by
        funext args
        simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
          FiberBundle.extend_apply_self,T]
      exact (weightedJet_eq_smul_originalTensorReadout ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0 q' T hJ).trans (one_smul ℝ _)
    have hF := same_original_all_rank_end_frame_has_exact_native_energy_and_component_bounds
      S hGeom hν true p h (off z.2 t) 1 2 T
    obtain ⟨read,hread,_,_⟩ := same_original_end_fiber_coefficient_has_its_actual_isometric_inverse
      S true p (off z.2 t)
    have hComp (i : Fin 3) : ‖f z i‖ ≤ ‖Q‖ := by
      have hval : f z i = I (C (T ![fr 0,fr i.succ])) :=
        actualMixedOutgoingEquationTape_positive_literal S c off z.2 t h i
      calc
        ‖f z i‖ = ‖read (T ![fr 0,fr i.succ])‖ :=
          congrArg norm (hval.trans (hread _).symm)
        _ = ‖T ![fr 0,fr i.succ]‖ := read.norm_map _
        _ ≤ ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
            ASDAdjoint.AdjointModel g q' ASDDomains.coefficientBasis T‖ := by
          have ha : (fun l : Fin 2 => fr (![0,i.succ] l)) = ![fr 0,fr i.succ] := by
            funext l
            refine Fin.cases ?_ (fun j : Fin 1 => ?_) l
            · rfl
            · have hj : j = 0 := Subsingleton.elim _ _
              subst j
              rfl
          rw [← ha]
          exact hF.2 ![0,i.succ]
        _ = ‖Q‖ := congrArg norm hQ.symm
    have hSq : ‖f z‖ ^ 2 ≤ 3 * ‖Q‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        (∑ i : Fin 3, ‖f z i‖ ^ 2) ≤ ∑ _ : Fin 3, ‖Q‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hComp i) 2)
        _ = 3 * ‖Q‖ ^ 2 := by simp [Finset.sum_const,nsmul_eq_mul]
    rw [show row z = Q from dite_eq_left h]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    nlinarith [sq_nonneg ‖Q‖]
  · have hf0 : f z = 0 := by unfold f actualMixedOutgoingEquationTape; rw [dite_eq_right h]
    simp only [hf0,row,dite_eq_right h,norm_zero,mul_zero,le_refl]

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

universe u
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open private coreConnection_apply
  from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private endMatrix endMatrix_realEndInclusion matrixAction complex_end_action_from_columns
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection

/-- The same τ from the mixed Cartan theorem is the actual time-direction
 matrix of the *full* core connection in the same positive-end framing:
 subtract the ordinary derivative from the actual native derivative. This is
 not a temporal-gauge choice for that connection. -/
theorem the_same_outward_axial_color_is_the_actual_full_connection_temporal_matrix
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    let B := Complement (ASDGeometry.endKnot (K := K) true)
    ∀ (a : CobordismPerturbations.ConnectionCore S)
      (off : ∀ (y : B) (t : Completion.PositiveTime),
        ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk))
      (r : Completion.PositiveTime) (_hr : 1 < r.val) (y : B)
      (s : ASDConfiguration.Section E), ASDConfiguration.SmoothSection E s →
      let p : UnitS3 × Completion.PositiveTime := (y.val,r)
      let q := ASDGeometry.endPoint G true p (off y r)
      let fr := actualEndMetricFrame S true p (off y r) 1
      let v : TangentSpace Completion.ambientEndModel p := (0,1)
      let τ := sameOutwardAxialComponent S a off r y.val
      ASDReference.endCoefficient E true q (CobordismPerturbations.coreConnection S a s q (fr 0)) =
        mvfderiv Completion.ambientEndModel (ASDReference.endSection E true s) p v +
        WithLp.toLp 2 (fun i : Fin 2 => ∑ j : Fin 2, SU2HilbertTrace.toMatrix τ i j *
          ASDReference.endCoefficient E true q (s q) j) := by
  classical
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro a off r hr y s hs
  let p : UnitS3 × Completion.PositiveTime := (y.val,r)
  let q := ASDGeometry.endPoint G true p (off y r)
  let fr := actualEndMetricFrame S true p (off y r) 1
  let v : TangentSpace Completion.ambientEndModel p := (0,1)
  let τ := sameOutwardAxialComponent S a off r y.val
  let Z := a.val.val q ![fr 0]
  let I := AdjointModelIdentification.modelIdentification.val
  let C := originalActualAdjointEndCoefficientLinear E true q
  let read := ASDReference.endCoefficient E true q
  let dyd := mvfderiv Completion.ambientEndModel (ASDReference.endSection E true s) p v
  have hRef0 := hGeom.ends true s hs p hr (off y r) v
  have hSpatial : ASDGeometry.endSpatialVector G true p (off y r) v = 0 :=
    same_original_end_spatial_tangent_is_the_actual_product_projection G true p (off y r) v
  have hRef : read (S.reference.val.val s q (fr 0)) = dyd := by
    change read (S.reference.val.val s q (fr 0)) = dyd +
      WithLp.toLp 2 (fun i : Fin 2 => ∑ j : Fin 2,
        (S.boundary true).val (ASDGeometry.endBoundaryPoint G true p (off y r))
          (ASDGeometry.endSpatialVector G true p (off y r) v) i j *
          ASDReference.endSection E true s p j) at hRef0
    rw [hSpatial,map_zero] at hRef0
    have h0 : (WithLp.toLp 2 (fun i : Fin 2 => ∑ j : Fin 2,
        (0 : Matrix2) i j * ASDReference.endSection E true s p j) : SU2Model) = 0 := by
      apply PiLp.ext
      intro i
      simp
    rw [h0,add_zero] at hRef0
    exact hRef0
  have hτ : τ = I (C Z) := by
    have hy : y.val ∈ (complementOpen (ASDGeometry.endKnot (K := K) true) : Set UnitS3) := y.property
    unfold τ sameOutwardAxialComponent
    rw [dite_eq_left hy] <;> rfl
  have hb : q.val ∈ E.outer.baseSet := by
    let ep : UnitS3 × Completion.EndTime := (y.val,Completion.positiveTimeToEndTime r)
    exact E.outer_end ⟨ep,rfl⟩
  obtain ⟨U,hU⟩ := original_actual_end_framing_is_unitary E true p (off y r)
  obtain ⟨V,hV⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E true p (off y r)
  have hCo : C Z = V Z := by
    rw [original_actual_adjoint_end_coefficient_linear_full_value]
    change originalModelAdjointCoefficientRetraction
      ((originalActualEndomorphismCoefficient E true q Z).restrictScalars ℝ) = V Z
    have hConj : ASDAdjoint.AdjointFiber.realEndInclusion SU2Model (V Z) =
        (originalActualEndomorphismCoefficient E true q Z).restrictScalars ℝ := by
      change (ASDAdjoint.AdjointFiber.toEnd SU2Model (V Z)).restrictScalars ℝ = _
      rw [hV Z]
    rw [← hConj,original_model_adjoint_coefficient_retraction_full_value]
  have hAct : read (ASDAdjoint.AdjointFiber.toEnd _ Z (s q)) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (C Z) (read (s q)) := by
    have heq := DFunLike.congr_fun (hV Z) (read (s q))
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (V Z) (read (s q)) =
      originalActualEndomorphismCoefficient E true q Z (read (s q)) at heq
    rw [hCo,heq]
    have hre := original_actual_endomorphism_coefficient_full_value E true q hb Z (read (s q))
    change originalActualEndomorphismCoefficient E true q Z (read (s q)) =
      read (ASDAdjoint.AdjointFiber.toEnd _ Z (E.outer.symmL ℂ q.val (read (s q)))) at hre
    rw [hre]
    exact congrArg (read ∘ ASDAdjoint.AdjointFiber.toEnd _ Z)
      (original_actual_end_framing_inverse_value E true q hb (s q)).symm
  have hMat : ASDAdjoint.AdjointFiber.toEnd SU2Model (C Z) (read (s q)) =
      matrixAction (SU2HilbertTrace.toMatrix τ) (read (s q)) := by
    rw [hτ]
    apply PiLp.ext
    intro i
    have h := complex_end_action_from_columns (ASDAdjoint.AdjointFiber.toEnd SU2Model (C Z)) (read (s q)) i
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (C Z) (read (s q)) i =
      ∑ j : Fin 2, endMatrix (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model (C Z)) i j *
        read (s q) j at h
    rw [endMatrix_realEndInclusion] at h
    exact h
  have hreadAdd (x y : E.Fiber q) : read (x+y) = read x + read y := by
    calc
      read (x+y) = U (x+y) := (hU (x+y)).symm
      _ = U x + U y := map_add _ _ _
      _ = read x + read y := congrArg₂ (· + ·) (hU x) (hU y)
  change read (CobordismPerturbations.coreConnection S a s q (fr 0)) =
    dyd + matrixAction (SU2HilbertTrace.toMatrix τ) (read (s q))
  rw [coreConnection_apply,hreadAdd,hRef]
  exact congrArg (dyd + ·) (hAct.trans hMat)

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution

universe u
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyCutCompletesInItsTrueZeroOrder
open FloerPerturbations FloerGeometricContracts FloerCriticalContracts BoundaryOrbifoldSobolev

/-- Lit from the same pulled perturbation and its actual outgoing restriction:
the actual tangential derivative of the axial component plus its commutator
with the same restricted connection. Its zero extension is only bookkeeping. -/
noncomputable def actualMixedOutgoingCovariantAxialTape
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (off : ∀ (y : Complement (ASDGeometry.endKnot (K := K) true)) (t : Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk))
    (z : ℝ × Complement (ASDGeometry.endKnot (K := K) true)) : NativeBodySliceFiber := by
  classical
  exact if ht : (1 : ℝ) < z.1 then
    let t : Completion.PositiveTime := ⟨z.1,zero_lt_one.trans ht⟩
    WithLp.toLp 2 (fun i => sameOriginalSliceCovariantAxialColor S a R off t ht z.2 i)
    else 0

/-- Same outgoing physical body trace, using the unaltered original curvature
increment and the same positive axial component. The boundedness assertion
concerns the product measure; the strong derivative is the actual Hilbert
slice derivative on the open outgoing end, not a temporal gauge condition. -/
def ExpectedWholeB2790 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let G := S.completion
    let M := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : MeasurableSpace M := borel M
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    let μ := patchedConeMeasure Y (ν : ℝ)
    let σ (entry : ℝ) := (volume : Measure ℝ).restrict (Ioi entry)
    let H := Lp NativeBodySliceFiber 2 μ
    let W := EuclideanSpace ℝ (Fin 3 × Fin ASDDomains.coefficientDimension)
    ∀ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0) (A : SmoothConnection Y) (c : Core Y ν ell hn A k),
      coreConnection A c.val = S.boundary true →
      ∀ a : CobordismPerturbations.ConnectionCore S,
      ∃ (Rbody : CobordismPerturbations.EndRestrictionOutput S
          (CobordismPerturbations.coreConnection S a))
        (off : ∀ (y : B) (t : Completion.PositiveTime),
          ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk))
        (c₂ : CobordismPerturbations.EquationCore S) (raw : ℝ × B → W)
        (F : Fin 3 → ℝ → B → NativeBodySliceFiber),
        let Mix := actualMixedOutgoingEquationTape S c₂ off
        let DG := actualMixedOutgoingCovariantAxialTape S a Rbody off
        MemLp raw 2 ((σ 1).prod μ) ∧ MemLp Mix 2 ((σ 1).prod μ) ∧ MemLp DG 2 ((σ 1).prod μ) ∧
        (∀ᵐ z : ℝ × B ∂((σ 1).prod μ), ∀ (ht : (1 : ℝ) < z.1) (i : Fin 3)
          (α : Fin ASDDomains.coefficientDimension),
          let y : B := z.2
          let t : Completion.PositiveTime := ⟨z.1,(zero_lt_one : (0 : ℝ) < 1).trans ht⟩
          let p : UnitS3 × Completion.PositiveTime := (y.val,t)
          let hp : ASDGeometry.openEndMap (d := disk) true p ∉ range (Completion.surfaceMap disk) := off y t
          let q : ASDGeometry.Complement G := ASDGeometry.endPoint (K := K) (d := disk) G true p hp
          let fr : Fin 4 → Model 4 := actualEndMetricFrame S true p hp 1
          raw z (i,α) = CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
            ASDDomains.coefficientBasis q (c₂.val.val q ![fr 0,fr i.succ]) α) ∧
        (∀ (t : Completion.PositiveTime) (ht : 1 < t.val) (y : B),
          F 0 t.val y = normalizedNativeBodySlice S a Rbody t ht y ∧
          HasDerivAt (fun r => F 0 r y) (Mix (t.val,y) + DG (t.val,y)) t.val ∧
          F 1 t.val y = Mix (t.val,y) + DG (t.val,y)) ∧
        ∀ (entry : ℝ), 1 ≤ entry →
          ∃ (P DP : ℝ → H) (U : Bool → Lp H 2 (σ entry)),
          Continuous P ∧ Continuous DP ∧
          (∀ t, entry < t →
            (fun y => P t y) =ᵐ[μ] F 0 t ∧
            (fun y => DP t y) =ᵐ[μ] (fun y => Mix (t,y) + DG (t,y)) ∧
            HasDerivAt P (DP t) t) ∧
          (fun t => U false t) =ᵐ[σ entry] P ∧
          (fun t => U true t) =ᵐ[σ entry] DP

set_option maxHeartbeats 8500000 in
theorem the_same_original_body_trace_satisfies_its_actual_mixed_cartan_evolution :
    ExpectedWholeB2790.{u} := by
  unfold ExpectedWholeB2790
  intro K disk ν omega S hGeom hFrames
  classical
  let G := S.completion
  let M := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) := fun q => S.bundle.normedFiber q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) := fun q => S.bundle.hermitianFiber q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) := fun q => S.bundle.realNormedFiber q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := fun q => S.bundle.scalarTower q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : MeasurableSpace M := borel M
  dsimp only
  intro ell k hn A c hCenter a
  let Y := ASDGeometry.endKnot (K := K) true
  let B := Complement Y
  let μ := patchedConeMeasure Y (ν : ℝ)
  let σ (entry : ℝ) := (volume : Measure ℝ).restrict (Ioi entry)
  obtain ⟨Rbody,off,F,hLit,hF0,hFprime,hMem,hTrace⟩ :=
    the_same_original_body_core_supplies_its_actual_axial_L2_trace S hGeom ell k hn A c hCenter a
  obtain ⟨c₂,raw,hRaw,hSame,hRawLit⟩ :=
    original_raw_curvature_supplies_same_physical_equation_core_and_its_product_readout
      S hGeom hFrames a off
  let Mix := actualMixedOutgoingEquationTape S c₂ off
  let DG := actualMixedOutgoingCovariantAxialTape S a Rbody off
  have hMix := same_original_equation_core_mixed_tape_is_memLp S hGeom c₂ off
  have hCartan (t : Completion.PositiveTime) (ht : 1 < t.val) (y : B) :
      F 1 t.val y = Mix (t.val,y) + DG (t.val,y) := by
    let q := ASDGeometry.endPoint G true (y.val,t) (off y t)
    let fr := actualEndMetricFrame S true (y.val,t) (off y t) 1
    let I := AdjointModelIdentification.modelIdentification.val
    let C := originalActualAdjointEndCoefficientLinear S.bundle true q
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => SU2HilbertTrace.HilbertSU2)).injective
    funext i
    change F 1 t.val y i = Mix (t.val,y) i + DG (t.val,y) i
    have h0' := hLit 0 t ht y i
    change (F 0 t.val y) i = I (C (CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val a.val.val 0 q
      (fun _ : Fin 1 => fr i.succ))) at h0'
    have hSlots₀ : (fun _ : Fin 1 => fr i.succ) = ![fr i.succ] := by
      funext l
      have hl : l = 0 := Subsingleton.elim _ _
      subst l
      rfl
    have h0 : (F 0 t.val y) i = I (C (a.val.val q ![fr i.succ])) := by
      simpa only [hSlots₀,CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self] using h0'
    have hRead : I (C (a.val.val q ![fr i.succ])) = (normalizedNativeBodySlice S a Rbody t ht y) i :=
      h0.symm.trans (congrArg (fun u : NativeBodySliceFiber => u i) (hF0 t ht y))
    have h1 := hLit 1 t ht y i
    change F 1 t.val y i = I (C (CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val a.val.val 1 q
      (fun l : Fin 2 => if l.val < 1 then fr 0 else fr i.succ))) at h1
    have hArgs : (fun l : Fin 2 => if l.val < 1 then fr 0 else fr i.succ) = ![fr 0,fr i.succ] := by
      funext l
      refine Fin.cases ?_ (fun j : Fin 1 => ?_) l
      · rfl
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
    rw [hArgs] at h1
    have hDG : DG (t.val,y) i = sameOriginalSliceCovariantAxialColor S a Rbody off t ht y i := by
      unfold DG actualMixedOutgoingCovariantAxialTape
      rw [dite_eq_left ht]
    rw [h1,show Mix (t.val,y) i = sameOriginalMixedCurvatureColor S a off t y i from hSame t ht y i,hDG]
    exact (same_original_mixed_curvature_and_true_slice_axial_covariant_derivative_equal_time_jet
      S hGeom a Rbody off t ht y i hRead).symm
  have hDG : MemLp DG 2 ((σ 1).prod μ) := by
    let cut : Set (ℝ × B) := Prod.fst ⁻¹' Ioi (1 : ℝ)
    have hm : MeasurableSet cut := measurable_fst isOpen_Ioi.measurableSet
    have hD : DG = cut.indicator (fun z : ℝ × B => F 1 z.1 z.2 - Mix z) := by
      funext z
      by_cases hz : (1 : ℝ) < z.1
      · rw [indicator_of_mem (show z ∈ cut from hz)]
        let t : Completion.PositiveTime := ⟨z.1,zero_lt_one.trans hz⟩
        have hh := hCartan t hz z.2
        change F 1 z.1 z.2 = Mix z + DG z at hh
        rw [hh]
        abel
      · rw [indicator_of_notMem (show z ∉ cut from hz)]
        unfold DG actualMixedOutgoingCovariantAxialTape
        rw [dite_eq_right hz]
    rw [hD]
    exact ((hMem 1).sub hMix).indicator hm
  refine ⟨Rbody,off,c₂,raw,F,hRaw,hMix,hDG,hRawLit,?_,?_⟩
  · intro t ht y
    refine ⟨hF0 t ht y,?_,hCartan t ht y⟩
    rw [← hCartan t ht y]
    exact (hFprime t.val ht y).1
  · intro entry he
    obtain ⟨P,DP,U,hP,hDP,hPD,hU₀,hU₁,_out⟩ := hTrace entry he
    refine ⟨P,DP,U,hP,hDP,?_,hU₀,hU₁⟩
    intro t ht
    obtain ⟨hP₀,hDP₀,hDer⟩ := hPD t ht
    have hOne : 1 < t := he.trans_lt ht
    let tp : Completion.PositiveTime := ⟨t,zero_lt_one.trans hOne⟩
    exact ⟨hP₀,hDP₀.trans (Eventually.of_forall fun y => hCartan tp hOne y),hDer⟩

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
open Lean
run_cmd do
  let main := ``the_same_original_body_trace_satisfies_its_actual_mixed_cartan_evolution
  let actualRaw := ``original_raw_curvature_supplies_same_physical_equation_core_and_its_product_readout
  let rankTwo := ``same_original_equation_core_mixed_tape_is_memLp
  let trace := ``KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace.the_same_original_body_core_supplies_its_actual_axial_L2_trace
  let raw := ``KnotHolonomy.ProofExecution20261113.OriginalASDRawOutgoingProductReadsItsActualCurvatureContraction.the_same_original_raw_outgoing_product_reads_its_actual_curvature_contraction
  let point := ``same_original_mixed_curvature_and_true_slice_axial_covariant_derivative_equal_time_jet
  let std := #[``Classical.choice,``propext,``Quot.sound]
  for decl in #[rankTwo,actualRaw,main] do
    let some c := (← getEnv).find? decl | throwError m!"B2790 missing required declaration: {decl}"
    let some v := c.value? (allowOpaque := true) | throwError m!"B2790 missing proof: {decl}"
    let checked ← if decl == main then do
      let deps ← collectAxioms decl
      pure (deps.all std.contains)
    else pure true
    unless !c.type.hasSorry && !v.hasSorry && !v.hasMVar && checked do
      throwError m!"B2790 nonstandard or incomplete proof: {decl}"
    logInfo m!"B2790_ORIGINAL_CARTAN_LEAF_STD3 {decl}"
  for (decl, head, minArgs) in #[(main,trace,13),(actualRaw,raw,14),(main,point,14)] do
    let some c := (← getEnv).find? decl | throwError "B2790 missing audited caller"
    let some v := c.value? (allowOpaque := true) | throwError "B2790 missing actual application body"
    let some direct := v.find? (fun e => e.isApp && e.getAppFn.isConstOf head && minArgs ≤ e.getAppArgs.size) | throwError m!"B2790 missing saturated application {head}"
    let arity := direct.getAppArgs.size
    logInfo m!"B2790_PROVEN_NATIVE_APPLICATION {head} argc={arity}"

end KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution


namespace KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
open Lean in
run_cmd do
  let n := ``the_same_outward_axial_color_is_the_actual_full_connection_temporal_matrix
  let some c := (← getEnv).find? n | throwError "missing actual full time direction proof"
  let some v := c.value? (allowOpaque := true) | throwError "no actual full direction term"
  let ax ← collectAxioms n
  let std := #[``Classical.choice,``propext,``Quot.sound]
  unless !c.type.hasSorry && !v.hasSorry && !v.hasMVar && ax.all std.contains do
    throwError "actual full time direction not established"
  logInfo "B2790_SAME_ACTUAL_FULL_CORE_TEMPORAL_MATRIX_NATIVE_STD3"
end KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
