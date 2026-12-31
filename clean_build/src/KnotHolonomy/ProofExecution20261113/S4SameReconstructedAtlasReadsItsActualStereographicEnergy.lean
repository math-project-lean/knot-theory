import KnotHolonomy.ProofExecution20261113.S4SameReconstructedFundamentalGamma
import KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereConnectionKeepsItsSameMetricDeterminantAndASD
import KnotHolonomy.ProofExecution20261113.S4SameStereographicColumnsExtendAndCommute
import KnotHolonomy.ProofExecution20261113.OriginalStereographicCurvatureReadsItsActualFlatEnergy

noncomputable section

open Set Function Manifold Bundle Matrix KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric (S4 E4 sphereMap basis nativeTangent physicalSixPair)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead curvatureRow)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise Bundle InnerProductSpace BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.S4SameReconstructedAtlasReadsItsActualStereographicEnergy

universe v

set_option backward.isDefEq.respectTransparency false in
def ExpectedWholeB2573 : Prop :=
  let I := 𝓘(ℝ, E4)
  let F := ASDSectors.SU2Model
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let coord := fun (c : Bool) (p : S4) => S4NativeGlobalCurvature.chartOPH c p
  ∀ (ι : Type v) (N : ASDSectors.NativeSU2Bundle.{0} S4)
    (Z : VectorBundleCore ℝ S4 F ι) (sm : Z.IsContMDiff I ∞)
    (trans : ι → ι → S4 → M)
    (a : ι → Fin 2 → Fin 2 → (p : S4) → TangentSpace I p →L[ℝ] ℂ)
    (A : CovariantDerivative I F N.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (σ : (p : S4) → N.Fiber p),
      ContMDiff I 𝓘(ℝ,ℂ) ∞ f →
      ContMDiff I (I.prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (σ p)) →
      ∀ (p : S4) (w : TangentSpace I p),
        A (fun q => f q • σ q) p w = f p • A σ p w + (mvfderiv I f p w) • σ p),
    letI : Z.IsContMDiff I ∞ := sm
    letI : ∀ p : S4, NormedAddCommGroup (Z.Fiber p) :=
      fun _ => inferInstanceAs (NormedAddCommGroup F)
    letI : ∀ p : S4, NormedSpace ℝ (Z.Fiber p) := fun _ => inferInstanceAs (NormedSpace ℝ F)
    let form := fun i (p : S4) (w : TangentSpace I p) => Matrix.of (fun j k => a i j k p w)
    ∀ AZ : CovariantDerivative I F Z.Fiber,
      N.Fiber = Z.Fiber →
      HEq N.totalTopology Z.toTopologicalSpace →
      HEq N.fiberBundle Z.fiberBundle →
      HEq N.realVectorBundle Z.vectorBundle →
      (∀ p : S4, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup F)) →
      (∀ p : S4, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ F)) →
      (∀ p : S4, HEq (N.realNormedFiber p) (inferInstance : NormedSpace ℝ F)) →
      HEq A AZ →
      (∀ i j p (w : F), Z.coordChange i j p w = Matrix.toEuclideanLin (trans j i p) w) →
      (∀ (i : ι) (σ : (p : S4) → Z.Fiber p) (p : S4), p ∈ Z.baseSet i →
        MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun q : S4 => (⟨q,σ q⟩ : Z.TotalSpace)) p →
        ∀ w : TangentSpace I p,
          ((Z.localTriv i) (⟨p,AZ σ p w⟩ : Z.TotalSpace)).2 =
            (show F from mfderiv I 𝓘(ℝ,F)
                (fun q : S4 => ((Z.localTriv i) (⟨q,σ q⟩ : Z.TotalSpace)).2) p w) +
              Matrix.toEuclideanLin (form i p w) (((Z.localTriv i) (⟨p,σ p⟩ : Z.TotalSpace)).2)) →
      ∀ (domain : Bool → ι → Set E4) (C : Bool → ι → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        (∀ c i, IsOpen (domain c i)) →
        (∀ c i j, ContDiffOn ℝ ∞ (C c i j) (domain c i)) →
        (∀ c i, MapsTo (sphereMap c) (domain c i) (Z.baseSet i)) →
        (∀ c i x, x ∈ domain c i → ∀ q : Fin 6,
          let V := fun j k => curvatureRow (fun l => C c i l x)
            (fun j l => fderiv ℝ (C c i l) x (basis j)) j k
          V (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q) +
          V (ASDGeometry.pairFirst (ASDGeometry.complementaryPair q))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair q)) = 0) →
        (∀ c i p w, p ∈ sphereMap c '' domain c i →
          form i p w = ∑ j : Fin 4,
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord c p)
              (mfderiv I 𝓘(ℝ,E4) (coord c) p w)) j • matrixRead (C c i j (coord c p))) →
        ∀ (c : Bool) (anchor : S4) (x : E4), x ∈ domain c (Z.indexAt anchor) →
          (sphereMap c x ∈ (S4LocalTwistedCharts.fundamentalChart N anchor).baseSet) ∧
          ∀ hx : sphereMap c x ∈ (S4LocalTwistedCharts.fundamentalChart N anchor).baseSet,
            let i := Z.indexAt anchor
            let K := fun j l =>
              S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC
                anchor (sphereMap c x) hx
                (exteriorPower.ιMulti ℝ 2 ![nativeTangent c x (basis j), nativeTangent c x (basis l)])
            let V := fun j l => curvatureRow (fun k => C c i k x)
              (fun k m => fderiv ℝ (C c i m) x (basis k)) j l
            (∀ j, S4FundamentalConnectionCoordinates.fundamentalGamma N A anchor (sphereMap c x)
              (nativeTangent c x (basis j)) = matrixRead (C c i j x)) ∧
            (∀ j l, K j l = matrixRead (V j l)) ∧
            (∀ j l, V l j = -V j l) ∧
            physicalSixPair K = coordinateTwoSquare V

end KnotHolonomy.ProofExecution20261113.S4SameReconstructedAtlasReadsItsActualStereographicEnergy

namespace KnotHolonomy.ProofExecution20261113.S4SameReconstructedAtlasReadsItsActualStereographicEnergy

universe v

theorem the_same_reconstructed_atlas_reads_its_actual_stereographic_energy :
    ExpectedWholeB2573.{v} := by
  dsimp only [ExpectedWholeB2573]
  intro ι N Z sm trans a A hA hC AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm
    hSameA hTransition hLocal domain C hOpen hSmooth hMaps hASD hForm c anchor x hxDomain
  let i := Z.indexAt anchor
  have hGammaChart :=
    S4SameReconstructedFundamentalGamma.same_native_fundamental_gamma_is_original_chart_form.{v}
      ι N Z sm trans a A AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm hSameA
      hTransition hLocal anchor
  have hRows :=
    OriginalRemovedSphereConnectionKeepsItsSameMetricDeterminantAndASD.the_same_chart_physical_fields_supply_the_native_rows
      (fun d => domain d i) (fun d => C d i) (fun _ => a i)
      (fun d => hOpen d i) (fun d j => hSmooth d i j) (fun d y hy q => hASD d i y hy q)
      (by
        intro d p w hp
        cases d
        · exact hForm false i p w hp
        · exact hForm true i p w hp)
  obtain ⟨U₀, W, hOpen₀, hx₀, hMap₀, _, hColumns₀, hBracket₀⟩ :=
    S4SameStereographicColumnsExtendAndCommute.the_actual_stereographic_columns_extend_to_smooth_fields_and_commute_locally
      c x (Z.baseSet i) (Z.isOpen_baseSet i) (hMaps c i hxDomain)
  let U := U₀ ∩ domain c i
  have hU : IsOpen U := hOpen₀.inter (hOpen c i)
  have hxU : x ∈ U := ⟨hx₀, hxDomain⟩
  have hChart (y : E4) (hy : y ∈ U) :
      sphereMap c y ∈ (S4LocalTwistedCharts.fundamentalChart N anchor).baseSet := by
    rw [hGammaChart.1]
    exact (hMap₀ hy.1).1
  have hGamma (y : E4) (hy : y ∈ U) (j : Fin 4) :
      S4FundamentalConnectionCoordinates.fundamentalGamma N A anchor (sphereMap c y)
        (nativeTangent c y (basis j)) = matrixRead (C c i j y) :=
    (hGammaChart.2 (sphereMap c y) (hMaps c i hy.2) (nativeTangent c y (basis j))).trans
      (hRows.2.1 c j y hy.2)
  refine ⟨hChart x hxU, ?_⟩
  intro hxChart
  refine ⟨hGamma x hxU, ?_⟩
  exact OriginalStereographicCurvatureReadsItsActualFlatEnergy.the_same_stereographic_curvature_reads_its_actual_flat_energy.{0}
    N A hA hC anchor c U (C c i) W hU
    (fun j => (hSmooth c i j).mono inter_subset_right) hChart
    (fun y hy j => (hColumns₀ y hy.1 j).1) (fun y hy j l => hBracket₀ y hy.1 j l)
    hGamma x hxU hxChart

end KnotHolonomy.ProofExecution20261113.S4SameReconstructedAtlasReadsItsActualStereographicEnergy

