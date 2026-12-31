import KnotHolonomy.ProofExecution20261113.OriginalSameSolvedTranslatedConnectionSuppliesItsWholeUnscaledAffineWeakRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTrueTranslatedTwoFormWorksForEveryWeakRepresentativeOfTheScaledNativeConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalTheSameScaledNativeCurvatureRecoversItsLinearAndBracketTermsInTheTrueEndFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open CovariantSobolev
open OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
set_option linter.style.haveILetI false
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private whole_native_curvature_witness from
  KnotHolonomy.ProofExecution20261113.OriginalSameSolvedTranslatedConnectionSuppliesItsWholeUnscaledAffineWeakRows
open private original_reference_vanishes_at_flat_ends from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalInverseScalingOfTheConfigurationSuppliesItsGenuineWeakCurvature

universe u

-- Scale inside the closed submodule. The zeroth L² slot commutes with this
-- operation only almost everywhere on representatives.
set_option maxHeartbeats 900000 in
private theorem scale_physical_row :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let Y₁ := originalNativeSobolevSubmodule S 1 k
    let lift := fun a : S.Configuration => (⟨a.val,a.property⟩ : Y₁)
    let enc := fun x : Y₁ => (⟨x.val,x.property⟩ : S.Configuration)
    ∀ (x : S.Configuration) (B : H) (t : ℝ), Phys x B →
      Phys (enc (t • lift x)) (t • B) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys
  let g := S.metricData.metric
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro Y₁ lift enc x B t hB
  let read := CovariantWeakSobolev.weightedTensor ad g
    (V := ASDAdjoint.Fiber E) b (p := 1) (fun _ => 1)
  change (fun q => read B q) =ᵐ[μ] (fun q => (1 : ℝ) • (x.val.ofLp 0) q) at hB
  change (fun q => read (t • B) q) =ᵐ[μ]
    (fun q => (1 : ℝ) • (t • x.val.ofLp 0) q)
  filter_upwards [hB, Lp.coeFn_smul t (x.val.ofLp 0)] with q hq ht
  change read B q = (1 : ℝ) • (x.val.ofLp 0) q at hq
  change (t • x.val.ofLp 0) q = t • (x.val.ofLp 0) q at ht
  have hread (V : H) : read V q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q b (V q) :=
    unweighted_tensor_readout b g V q
  calc
    read (t • B) q = t • read B q := by
      simp only [hread]
      let L := CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) (p := 1) ad g q b
      change L (t • B q) = t • L (B q)
      exact map_smul L t (B q)
    _ = (1 : ℝ) • (t • x.val.ofLp 0) q := by
      rw [hq, ht, one_smul, one_smul]

-- Keep the witnesses of this particular curvature. There is no need to
-- choose a preferred derivative or to identify representatives here.
set_option maxHeartbeats 900000 in
private theorem read_each_native_curvature_on_both_flat_ends :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let TF := ASDClosedGraph.TwoForm E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Weak := fun (a : H) (d : T 2) =>
      CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b a d
    S.GeometryConditions → S.BoundaryIsFlat →
    ∀ (z : S.Configuration) (F : TF), sameNativeWeakCurvature S z F →
      ∃ (a : H) (da : T 2), Phys z a ∧ Weak a da ∧
        ∀ e : Bool, ∀ᵐ p ∂μ.restrict (mid e), ∀ v w : Tan p,
          F p ![v,w] = da p ![v,w] - da p ![w,v] +
            originalAdjointCommutator (E.Fiber p) (a p ![v]) (a p ![w]) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys g ad b T h Emap U mid
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro TF Tan Weak hGeom hFlat x R hR
  obtain ⟨a, da, Fref, ha, hWeak, hRef, hId⟩ := hR
  refine ⟨a, da, ha, hWeak, ?_⟩
  change ∀ᵐ q ∂μ, ∀ (v w : Tan q) (z : E.Fiber q),
    ASDAdjoint.AdjointFiber.toEnd _ (R q ![v,w]) z =
      ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) z +
      ASDAdjoint.AdjointFiber.toEnd _ (da q ![v,w] - da q ![w,v]) z +
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v])
        (ASDAdjoint.AdjointFiber.toEnd _ (a q ![w]) z) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![w])
        (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) z) at hId
  have hEquation : ∀ᵐ q ∂μ, ∀ v w : Tan q,
      R q ![v,w] = Fref q ![v,w] + (da q ![v,w] - da q ![w,v]) +
        originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w]) := by
    filter_upwards [hId] with q hq
    intro v w
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    have hAdd (x y : ASDAdjoint.Fiber E q) :
        ASDAdjoint.AdjointFiber.toEnd _ (x + y) z =
          ASDAdjoint.AdjointFiber.toEnd _ x z + ASDAdjoint.AdjointFiber.toEnd _ y z := rfl
    change ASDAdjoint.AdjointFiber.toEnd _ (R q ![v,w]) z =
      ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w] + (da q ![v,w] - da q ![w,v]) +
        originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w])) z
    rw [hq v w z, hAdd, hAdd, original_adjoint_commutator_toEnd_apply]
    abel
  intro e
  have hh : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hRange : IsOpen {p : P | p.val ∈ Set.range (Emap e)} := by
    have emb : Topology.IsOpenEmbedding (Emap e) := by
      cases e
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    exact emb.isOpen_range.preimage continuous_subtype_val
  have hU : IsOpen (U e) := hRange.inter (isOpen_lt continuous_const hh)
  have hMid : MeasurableSet (mid e) :=
    (hU.inter ((isOpen_lt continuous_const hh).inter
      (isOpen_lt hh continuous_const))).measurableSet
  have hCoord (p : P) (hp : p ∈ U e) :
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G e z hz = p := by
    obtain ⟨z, hz⟩ := hp.1
    have hn : Emap e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    exact ⟨z, hn, Subtype.ext hz⟩
  have hZero (p : P) (hp : p ∈ U e) : Fref p = 0 := by
    obtain ⟨z, hz, rfl⟩ := hCoord p hp
    have ht : 1 < z.2.val := by
      have he : h (ASDGeometry.endPoint G e z hz) = z.2.val :=
        actualCompletedHeight_openEnd disk e z
      exact hp.2.trans_eq he
    exact original_reference_vanishes_at_flat_ends E S.boundary S.reference
      hFlat hGeom.ends Fref hRef e z ht hz
  filter_upwards [ae_restrict_of_ae hEquation, ae_restrict_mem hMid] with p hp hpm
  intro v w
  have hZ : Fref p ![v,w] = 0 :=
    congrArg (fun Z : Tan p [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E p => Z ![v,w])
      (hZero p hpm.1)
  rw [hp v w, hZ, zero_add]

-- The reference supplied by the original curvature is a global one.
-- Reuse it to produce a genuine curvature of the inverse-scaled point.
set_option maxHeartbeats 900000 in
theorem inverse_scaling_preserves_the_physical_row_and_every_native_curvature_has_its_flat_end_equation :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let TF := ASDClosedGraph.TwoForm E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Weak := fun (a : H) (d : T 2) =>
      CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b a d
    let Y₁ := originalNativeSobolevSubmodule S 1 k
    let lift := fun a : S.Configuration => (⟨a.val,a.property⟩ : Y₁)
    let enc := fun x : Y₁ => (⟨x.val,x.property⟩ : S.Configuration)
    S.GeometryConditions → S.BoundaryIsFlat →
      ∀ (u x : S.Configuration) (A B : H) (R : TF) (c : ℝ), 0 < c →
        Phys u A → Phys x B → sameNativeWeakCurvature S u R →
        let x' := enc (c⁻¹ • lift x)
        let B' := c⁻¹ • B
        Phys x' B' ∧ (∃ F' : TF, sameNativeWeakCurvature S x' F') ∧
        ∀ (z : S.Configuration) (F : TF), sameNativeWeakCurvature S z F →
          ∃ (a : H) (da : T 2), Phys z a ∧ Weak a da ∧
            ∀ e : Bool, ∀ᵐ p ∂μ.restrict (mid e), ∀ v w : Tan p,
              F p ![v,w] = da p ![v,w] - da p ![w,v] +
                originalAdjointCommutator (E.Fiber p) (a p ![v]) (a p ![w]) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys g ad b T h Emap U mid
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro TF Tan Weak Y₁ lift enc hGeom hFlat u x A B R c _hc _hA hB hR x' B'
  refine ⟨scale_physical_row S x B c⁻¹ hB, ?_,
    read_each_native_curvature_on_both_flat_ends S hGeom hFlat⟩
  obtain ⟨_, _, Fref, _, _, hRef, _⟩ := hR
  exact whole_native_curvature_witness S hGeom x' Fref hRef

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let TF := ASDClosedGraph.TwoForm E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Weak := fun (a : H) (d : T 2) =>
      CovariantWeakSobolev.WeakCovariantDerivative ad g S.nativeAdjoint.val b a d
    let Y₁ := originalNativeSobolevSubmodule S 1 k
    let lift := fun a : S.Configuration => (⟨a.val,a.property⟩ : Y₁)
    let enc := fun x : Y₁ => (⟨x.val,x.property⟩ : S.Configuration)
    S.GeometryConditions → S.BoundaryIsFlat →
      ∀ (u x : S.Configuration) (A B : H) (R : TF) (c : ℝ), 0 < c →
        Phys u A → Phys x B → sameNativeWeakCurvature S u R →
        let x' := enc (c⁻¹ • lift x)
        let B' := c⁻¹ • B
        Phys x' B' ∧ (∃ F' : TF, sameNativeWeakCurvature S x' F') ∧
        ∀ (z : S.Configuration) (F : TF), sameNativeWeakCurvature S z F →
          ∃ (a : H) (da : T 2), Phys z a ∧ Weak a da ∧
            ∀ e : Bool, ∀ᵐ p ∂μ.restrict (mid e), ∀ v w : Tan p,
              F p ![v,w] = da p ![v,w] - da p ![w,v] +
                originalAdjointCommutator (E.Fiber p) (a p ![v]) (a p ![w]) := inverse_scaling_preserves_the_physical_row_and_every_native_curvature_has_its_flat_end_equation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalInverseScalingOfTheConfigurationSuppliesItsGenuineWeakCurvature
