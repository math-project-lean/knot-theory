import KnotHolonomy.ProofExecution20261113.OriginalOneAdmittedSmoothCorrectionIsTheSameWeakCartanCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 470000000
set_option maxRecDepth 131000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators Classical
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces (sameNativeWeakCurvature)
open OriginalOneAdmittedSmoothCorrectionIsTheSameWeakCartanCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSelfDualTestEntersTheOriginalSolution

universe u

theorem the_same_physical_self_dual_test_enters_the_original_solution :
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
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    let W := fun (T : H) (j : Fin (k+1)) =>
      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val
    let _Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    0 < ν → S.GeometryConditions → Measured S →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference
      S.nativeAdjoint S.order (fun _ => 1) →
    ∀ α : H, CovariantSobolev.SmoothTensor ad α → (∀ j, MemLp (W α j) 2 μ) →
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (Z : ASDClosedGraph.TwoForm E),
    U.val.val = ASDAdjoint.addToConnection E S.reference.val.val α →
    ASDClosedGraph.CurvatureRepresents E U.val.val Z →
    ASDClosedGraph.selfDualPart E g Z = 0 →
    ∃ a : S.Solution,
      ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference S.nativeAdjoint
        S.order a.val α ∧
      (∀ j : Fin (k+1), ⇑(a.val.val j) =ᵐ[μ] W α j) ∧
      sameNativeWeakCurvature S a.val Z ∧
      (let R : H := fun q => (S.weight q)⁻¹ • α q
       let ready := fun b : H =>
         let T : H := fun q => (S.weight q)⁻¹ • b q
         let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet ad g
           S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q
         CovariantSobolev.SmoothTensor ad T ∧
           ∃ l : ℕ, 4 ≤ l ∧
             ∃ z : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val S.nativeAdjoint 1 l,
               ⇑(z.val 0) =ᵐ[μ] row 0
       4 ≤ k → CovariantSobolev.SmoothTensor ad R → (∀ j, MemLp (W R j) 2 μ) → ready α) := by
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
  intro μ k H ad g W _Emap hν hS hM hPDE α hα hMem U Z hU hZ hPlus
  obtain ⟨x, hx, hslots, V, F, hV, _, hWeak, hUnique⟩ :=
    one_admitted_smooth_correction_is_the_same_weak_cartan_curvature S hν hS hM α hα hMem
  have hZV : ASDClosedGraph.CurvatureRepresents E V.val.val Z := by
    rw [hV, ← hU]
    exact hZ
  have hSame : sameNativeWeakCurvature S x Z := (hUnique Z hZV).symm ▸ hWeak
  have hASD : ASDClosedGraph.WeakASD E J S.atlas g μ S.reference S.nativeAdjoint
      S.order (fun _ => 1) x := by
    obtain ⟨b, db, Fref, hb, hd, href, hId⟩ := hSame
    exact ⟨b, db, Fref, Z, hb, hd, href, hId,
      Filter.Eventually.of_forall fun q => congrFun hPlus q⟩
  refine ⟨⟨x, (hPDE x).mpr hASD⟩, hx, hslots, hSame, ?_⟩
  intro R _ready hk hR hRMem
  obtain ⟨z, _, hz, _⟩ :=
    one_admitted_smooth_correction_is_the_same_weak_cartan_curvature S hν hS hM R hR hRMem
  exact ⟨hR, k, hk, z, hz 0⟩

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
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    let W := fun (T : H) (j : Fin (k+1)) =>
      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val
    let _Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    0 < ν → S.GeometryConditions → Measured S →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference
      S.nativeAdjoint S.order (fun _ => 1) →
    ∀ α : H, CovariantSobolev.SmoothTensor ad α → (∀ j, MemLp (W α j) 2 μ) →
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (Z : ASDClosedGraph.TwoForm E),
    U.val.val = ASDAdjoint.addToConnection E S.reference.val.val α →
    ASDClosedGraph.CurvatureRepresents E U.val.val Z →
    ASDClosedGraph.selfDualPart E g Z = 0 →
    ∃ a : S.Solution,
      ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference S.nativeAdjoint
        S.order a.val α ∧
      (∀ j : Fin (k+1), ⇑(a.val.val j) =ᵐ[μ] W α j) ∧
      sameNativeWeakCurvature S a.val Z ∧
      (let R : H := fun q => (S.weight q)⁻¹ • α q
       let ready := fun b : H =>
         let T : H := fun q => (S.weight q)⁻¹ • b q
         let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet ad g
           S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j q
         CovariantSobolev.SmoothTensor ad T ∧
           ∃ l : ℕ, 4 ≤ l ∧
             ∃ z : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val S.nativeAdjoint 1 l,
               ⇑(z.val 0) =ᵐ[μ] row 0
       4 ≤ k → CovariantSobolev.SmoothTensor ad R → (∀ j, MemLp (W R j) 2 μ) → ready α) := the_same_physical_self_dual_test_enters_the_original_solution.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSelfDualTestEntersTheOriginalSolution
