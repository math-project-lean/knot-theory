import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedFixedKernelHasOneFiniteEnergyCoclosedComponent
import KnotHolonomy.ProofExecution20261113.OriginalAClosedAndCoclosedPrimitiveWithThatOnePhysicalJetVanishes
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroJetHasItsExactPhysicalRepresentative

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 160000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
open PhysicalTangentMetric.PhysicalTangent
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalTheSelectedFixedKernelHasOneFiniteEnergyCoclosedComponent
open OriginalAClosedAndCoclosedPrimitiveWithThatOnePhysicalJetVanishes
open OriginalASDZeroJetHasItsExactPhysicalRepresentative

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualPrimitiveSufficesForTheEntireSelectedFixedKernel

universe u

theorem one_actual_primitive_suffices_for_the_entire_selected_fixed_kernel :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → ActualSourceFrameReads S →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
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
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (A : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m A a →
    ∀ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m),
    (∀ q, ‖J q 0‖ = 1) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    let X := ASDLinearization.SourceSpace μ m
    let Y := ASDLinearization.TargetSpace μ m
    ∀ (Xhi : Submodule ℝ X) (Yhi : Submodule ℝ Y) (T : Xhi →L[ℝ] Yhi),
    ∀ hReal : ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ a Xhi Yhi T,
    let enc (x : Xhi) : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m :=
      ⟨x.val, by
        change x.val ∈ ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m
        rw [← hReal.1]
        exact x.property⟩
    let PhysOne := fun (x : Xhi) (D : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (enc x) D
    ∀ P₁ : Xhi →L[ℝ] Xhi,
    (∀ x D, PhysOne x D →
      (P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (D q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (D q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s))) →
    (∀ x, P₁ x = 0 → T x = 0 → ∀ D, PhysOne x D →
      (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (D q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (D q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
      let e := metricFrame g
      let α := fun (q : P) (i : Fin 4) => φ q * ⟪D q ![e q i], J q 0⟫_ℝ
      (∀ᵐ q ∂μ, (∑ i : Fin 4, α q i ^ 2) = φ q ^ 2 * ‖(x.val 0) q‖ ^ 2) →
      Integrable (fun q => ∑ i : Fin 4, α q i ^ 2) μ →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
          let test := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (e q i) * α q i
          Integrable test μ ∧ (∫ q, test q ∂μ) = 0) →
      ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
        (∀ᵐ q ∂μ, ∀ i, mvfderiv (𝓡 4) Φ q (e q i) = α q i)) →
    ∀ x, P₁ x = 0 → T x = 0 → x = 0 := by
  classical
  intro K disk ν omega S hGeom hFrame G P μ E g m φ Dref Aref Tan TanMap fixedTan
    hTan hWeight A a hback J c₀ hJ hJc hpar X Y Xhi Yhi T hReal enc PhysOne P₁ hfixed hprim x hP hx
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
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
  let _ : MeasurableSpace P := borel P
  obtain ⟨D, _, hD⟩ :=
    (the_original_asd_zero_jet_has_its_exact_physical_representative S).1
      m (fun _ => 1) (enc x)
  have hcomm := (hfixed x D hD).mp hP
  obtain ⟨hsq, hint, htest⟩ :=
    the_selected_fixed_kernel_has_one_finite_energy_coclosed_component
      S hGeom hFrame hTan hWeight A a hback J c₀ hJ hJc hpar Xhi Yhi T hReal x hx D hD hcomm
  obtain ⟨Φ, hΦ, hd⟩ := hprim x hP hx D hD hcomm hsq hint htest
  let α := fun (q : P) (i : Fin 4) => φ q * ⟪D q ![metricFrame g q i], J q 0⟫_ℝ
  apply Subtype.ext
  refine a_closed_and_coclosed_primitive_with_that_one_physical_jet_vanishes
    S hGeom hTan hWeight J hJ c₀ hJc (enc x) α Φ hΦ ?_ htest
  filter_upwards [hsq, hd] with q hq hdq
  exact ⟨hq, hdq⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → ActualSourceFrameReads S →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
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
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (A : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m A a →
    ∀ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m),
    (∀ q, ‖J q 0‖ = 1) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    let X := ASDLinearization.SourceSpace μ m
    let Y := ASDLinearization.TargetSpace μ m
    ∀ (Xhi : Submodule ℝ X) (Yhi : Submodule ℝ Y) (T : Xhi →L[ℝ] Yhi),
    ∀ hReal : ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ a Xhi Yhi T,
    let enc (x : Xhi) : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m :=
      ⟨x.val, by
        change x.val ∈ ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m
        rw [← hReal.1]
        exact x.property⟩
    let PhysOne := fun (x : Xhi) (D : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m
        (fun _ => 1) (enc x) D
    ∀ P₁ : Xhi →L[ℝ] Xhi,
    (∀ x D, PhysOne x D →
      (P₁ x = 0 ↔ ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (D q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (D q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s))) →
    (∀ x, P₁ x = 0 → T x = 0 → ∀ D, PhysOne x D →
      (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (D q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (D q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
      let e := metricFrame g
      let α := fun (q : P) (i : Fin 4) => φ q * ⟪D q ![e q i], J q 0⟫_ℝ
      (∀ᵐ q ∂μ, (∑ i : Fin 4, α q i ^ 2) = φ q ^ 2 * ‖(x.val 0) q‖ ^ 2) →
      Integrable (fun q => ∑ i : Fin 4, α q i ^ 2) μ →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
          let test := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (e q i) * α q i
          Integrable test μ ∧ (∫ q, test q ∂μ) = 0) →
      ∃ Φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧
        (∀ᵐ q ∂μ, ∀ i, mvfderiv (𝓡 4) Φ q (e q i) = α q i)) →
    ∀ x, P₁ x = 0 → T x = 0 → x = 0 := one_actual_primitive_suffices_for_the_entire_selected_fixed_kernel.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualPrimitiveSufficesForTheEntireSelectedFixedKernel
