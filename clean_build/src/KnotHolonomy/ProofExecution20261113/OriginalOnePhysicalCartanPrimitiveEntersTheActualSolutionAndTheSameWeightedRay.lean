import KnotHolonomy.ProofExecution20261113.OriginalOneActualCartanPrimitiveGivesTheUnperturbedSelfDualTest
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSelfDualTestEntersTheOriginalSolution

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
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators Classical
open scoped Matrix InnerProductSpace
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces (sameNativeWeakCurvature)

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCartanPrimitiveEntersTheActualSolutionAndTheSameWeightedRay

universe u

theorem one_physical_cartan_primitive_enters_the_actual_solution_and_the_same_weighted_ray :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Q := ASDGeometry.Complement G
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI : MeasurableSpace Q := borel _
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let ad := ASDAdjoint.AdjointModel
    let W := fun (T : H) (j : Fin (k+1)) =>
      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val
    0 < nu →
    S.GeometryConditions →
    Measured S →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference
      S.nativeAdjoint S.order (fun _ => 1) →
    4 ≤ k →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
        Aref (fun p => p₀ p.val (s p)) q v = p₀ q.val (Aref s q v)) →
    ∀ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
      (∀ (q : S.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        e.val q.val (((e.val q.val).symm w).1, 0) = S.normalReduction.projection q w) →
      let N := S.normalReduction.neighborhood
      ∃ (B : ASDClosedGraph.TwoForm E)
        (b : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
        (j : ∀ q : Q, ASDAdjoint.Fiber E q),
          (∀ q, ‖j q‖ = 1 ∧ ∀ x : E.Fiber q,
            ASDAdjoint.AdjointFiber.toEnd _ (j q) x =
              Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val x) - x)) ∧
          (B = fun q => (b q).smulRight (j q)) ∧
          ASDClosedGraph.CurvatureRepresents E Aref B ∧
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              let q := ASDGeometry.endPoint G side p hp
              B q = 0 ∧ b q = 0) ∧
          (∀ a : ASDGeometry.Complement G,
            let c := extChartAt (𝓡 4) a
            let φ := c.symm
            let dφ := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
            let α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) := fun z : Model 4 =>
              (b (φ z)).compContinuousLinearMap (dφ z)
            ∃ W : Set (Model 4), IsOpen W ∧ c a ∈ W ∧ W ⊆ c.target ∧
              ContDiffOn ℝ ∞ α W ∧ ∀ z ∈ W, extDeriv α z = 0) ∧
          (∀ s : Completion.Surface disk,
            let C := S.atlas.charts s
            let U := ASDGeometry.uniformizingSource G nu C.chart
            let UN := U ∩ ASDGeometry.uniformizingMap G nu C.chart ⁻¹' (N : Set (Completion.Ambient disk))
            IsOpen UN ∧
            ∃ f : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
              ContDiffOn ℝ ∞ f U ∧
              (∀ (z : ASDAdjoint.OffAxisSource nu C.chart),
                (ASDAdjoint.coverPoint nu C.chart z).val ∈ N →
                ∀ v : Fin 2 → Model 4,
                  f z.val v = b (ASDAdjoint.coverPoint nu C.chart z)
                    (fun i => ASDAdjoint.coverTangent nu C.chart z (v i))) ∧
              (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
                f (ASDAdjoint.deckCoordinates nu k z)
                  (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates nu k) z (v i)) = f z v) ∧
              ∀ z ∈ UN, extDeriv f z = 0) ∧
          let bplus := fun q => (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              bplus (ASDGeometry.endPoint G side p hp) = 0) ∧
          ∀ (w : ∀ p : Q, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
            (c : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
            (v : ASDAdjoint.CovariantTensor E 1),
            (∀ q X, v q ![X] = w q X • j q) →
            CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v →
            (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
              ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
            (∀ X Y : ASDConfiguration.VectorField (G := G),
              ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
              ∀ q : Q, c q ![X q,Y q] =
                mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
                mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
                w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) →
            (∀ q, (1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q)) = -bplus q) →
            (∀ i, MemLp (W v i) 2 μ) →
            let R : H := fun q => (S.weight q)⁻¹ • v q
            CovariantSobolev.SmoothTensor ad R →
            (∀ i, MemLp (W R i) 2 μ) →
            let Z : ASDClosedGraph.TwoForm E := fun q => B q + (c q).smulRight (j q)
            ∃ U : ASDConfiguration.SmoothSU2Connection E,
              U.val.val = ASDAdjoint.addToConnection E Aref v ∧
              (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
                ∀ (q : Q) (X : TangentSpace (𝓡 4) q),
                  U.val.val (fun p => p₀ p.val (s p)) q X = p₀ q.val (U.val.val s q X)) ∧
              ASDClosedGraph.CurvatureRepresents E U.val.val Z ∧
              ASDClosedGraph.selfDualPart E g Z = 0 ∧
              ∃ a : S.Solution,
                ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference S.nativeAdjoint
                  S.order a.val v ∧
                (∀ i : Fin (k+1), ⇑(a.val.val i) =ᵐ[μ] W v i) ∧
                sameNativeWeakCurvature S a.val Z ∧
                (let row := fun (i : ℕ) (q : Q) => CovariantSobolev.weightedJet ad g
                   S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) R i q
                 CovariantSobolev.SmoothTensor ad R ∧
                   ∃ l : ℕ, 4 ≤ l ∧
                     ∃ z : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val S.nativeAdjoint 1 l,
                       ⇑(z.val 0) =ᵐ[μ] row 0) := by
  classical
  intro K disk nu omega S G E g Aref Q p₀ J μ k H ad W
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  let _ : MeasurableSpace Q := borel Q
  let _ : BorelSpace Q := ⟨rfl⟩
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro hNu hGeom hMeasured hPDE hk hAbelian hKeeps L e hSplit hNormal _N
  obtain ⟨B, b, j, hj, hBj, hB, hEnd, hRegular, hCover, hPlusEnd, hPrimitive⟩ :=
    OriginalOneActualCartanPrimitiveGivesTheUnperturbedSelfDualTest.one_actual_cartan_primitive_gives_the_unperturbed_self_dual_test
      S hNu hGeom hAbelian hKeeps L e hSplit hNormal
  refine ⟨B, b, j, hj, hBj, hB, hEnd, hRegular, hCover, hPlusEnd, ?_⟩
  intro w c v hvw hv hw hc hEq hMem R hR hRMem Z
  obtain ⟨U, hU, hKeepU, hZ, hTest⟩ := hPrimitive w c v hvw hv hw hc
  have hPlus : ASDClosedGraph.selfDualPart E g Z = 0 := hTest.mpr hEq
  obtain ⟨a, ha, hJets, hWeak, hReady⟩ :=
    OriginalTheSamePhysicalSelfDualTestEntersTheOriginalSolution.the_same_physical_self_dual_test_enters_the_original_solution
      S hNu hGeom hMeasured hPDE v hv hMem U Z hU hZ hPlus
  exact ⟨U, hU, hKeepU, hZ, hPlus, a, ha, hJets, hWeak, hReady hk hR hRMem⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Q := ASDGeometry.Complement G
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI : MeasurableSpace Q := borel _
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let ad := ASDAdjoint.AdjointModel
    let W := fun (T : H) (j : Fin (k+1)) =>
      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val
    0 < nu →
    S.GeometryConditions →
    Measured S →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference
      S.nativeAdjoint S.order (fun _ => 1) →
    4 ≤ k →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
        Aref (fun p => p₀ p.val (s p)) q v = p₀ q.val (Aref s q v)) →
    ∀ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
      (∀ (q : S.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        e.val q.val (((e.val q.val).symm w).1, 0) = S.normalReduction.projection q w) →
      let N := S.normalReduction.neighborhood
      ∃ (B : ASDClosedGraph.TwoForm E)
        (b : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
        (j : ∀ q : Q, ASDAdjoint.Fiber E q),
          (∀ q, ‖j q‖ = 1 ∧ ∀ x : E.Fiber q,
            ASDAdjoint.AdjointFiber.toEnd _ (j q) x =
              Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val x) - x)) ∧
          (B = fun q => (b q).smulRight (j q)) ∧
          ASDClosedGraph.CurvatureRepresents E Aref B ∧
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              let q := ASDGeometry.endPoint G side p hp
              B q = 0 ∧ b q = 0) ∧
          (∀ a : ASDGeometry.Complement G,
            let c := extChartAt (𝓡 4) a
            let φ := c.symm
            let dφ := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
            let α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) := fun z : Model 4 =>
              (b (φ z)).compContinuousLinearMap (dφ z)
            ∃ W : Set (Model 4), IsOpen W ∧ c a ∈ W ∧ W ⊆ c.target ∧
              ContDiffOn ℝ ∞ α W ∧ ∀ z ∈ W, extDeriv α z = 0) ∧
          (∀ s : Completion.Surface disk,
            let C := S.atlas.charts s
            let U := ASDGeometry.uniformizingSource G nu C.chart
            let UN := U ∩ ASDGeometry.uniformizingMap G nu C.chart ⁻¹' (N : Set (Completion.Ambient disk))
            IsOpen UN ∧
            ∃ f : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
              ContDiffOn ℝ ∞ f U ∧
              (∀ (z : ASDAdjoint.OffAxisSource nu C.chart),
                (ASDAdjoint.coverPoint nu C.chart z).val ∈ N →
                ∀ v : Fin 2 → Model 4,
                  f z.val v = b (ASDAdjoint.coverPoint nu C.chart z)
                    (fun i => ASDAdjoint.coverTangent nu C.chart z (v i))) ∧
              (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
                f (ASDAdjoint.deckCoordinates nu k z)
                  (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates nu k) z (v i)) = f z v) ∧
              ∀ z ∈ UN, extDeriv f z = 0) ∧
          let bplus := fun q => (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              bplus (ASDGeometry.endPoint G side p hp) = 0) ∧
          ∀ (w : ∀ p : Q, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
            (c : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
            (v : ASDAdjoint.CovariantTensor E 1),
            (∀ q X, v q ![X] = w q X • j q) →
            CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v →
            (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
              ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
            (∀ X Y : ASDConfiguration.VectorField (G := G),
              ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
              ∀ q : Q, c q ![X q,Y q] =
                mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
                mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
                w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) →
            (∀ q, (1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q)) = -bplus q) →
            (∀ i, MemLp (W v i) 2 μ) →
            let R : H := fun q => (S.weight q)⁻¹ • v q
            CovariantSobolev.SmoothTensor ad R →
            (∀ i, MemLp (W R i) 2 μ) →
            let Z : ASDClosedGraph.TwoForm E := fun q => B q + (c q).smulRight (j q)
            ∃ U : ASDConfiguration.SmoothSU2Connection E,
              U.val.val = ASDAdjoint.addToConnection E Aref v ∧
              (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
                ∀ (q : Q) (X : TangentSpace (𝓡 4) q),
                  U.val.val (fun p => p₀ p.val (s p)) q X = p₀ q.val (U.val.val s q X)) ∧
              ASDClosedGraph.CurvatureRepresents E U.val.val Z ∧
              ASDClosedGraph.selfDualPart E g Z = 0 ∧
              ∃ a : S.Solution,
                ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference S.nativeAdjoint
                  S.order a.val v ∧
                (∀ i : Fin (k+1), ⇑(a.val.val i) =ᵐ[μ] W v i) ∧
                sameNativeWeakCurvature S a.val Z ∧
                (let row := fun (i : ℕ) (q : Q) => CovariantSobolev.weightedJet ad g
                   S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) R i q
                 CovariantSobolev.SmoothTensor ad R ∧
                   ∃ l : ℕ, 4 ≤ l ∧
                     ∃ z : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val S.nativeAdjoint 1 l,
                       ⇑(z.val 0) =ᵐ[μ] row 0) := one_physical_cartan_primitive_enters_the_actual_solution_and_the_same_weighted_ray.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCartanPrimitiveEntersTheActualSolutionAndTheSameWeightedRay
