import KnotHolonomy.ProofExecution20261113.S4SameReconstructedAtlasReadsItsActualStereographicEnergy
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy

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

namespace KnotHolonomy.ProofExecution20261113.S4SameAtlasWedgeReadsItsActualFlatTwoChartDensity

universe v

set_option backward.isDefEq.respectTransparency false

def ExpectedWholeB2593 : Prop :=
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
        ∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (TangentSpace I p) ℂ (Fin 4))
          (up : S4 → ℂ),
          (∀ (anchor p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart N anchor).baseSet)
            (e : Fin 4 → TangentSpace I p),
            let K := fun i j : Fin 4 =>
              S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC
                anchor p hp (exteriorPower.ιMulti ℝ 2 ![e i, e j])
            wedgeForm p e = (2 : ℂ) * Matrix.trace
              (K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2)) →
          (∀ (p : S4) (e : Fin 4 → TangentSpace I p),
            wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * up p) →
          ∀ (c : Bool) (anchor : S4) (x : E4), x ∈ domain c (Z.indexAt anchor) →
            (sphereMap c x ∈ (S4LocalTwistedCharts.fundamentalChart N anchor).baseSet) ∧
            let V := fun j l => curvatureRow (fun k => C c (Z.indexAt anchor) k x)
              (fun k m => fderiv ℝ (C c (Z.indexAt anchor) m) x (basis k)) j l
            ((up (sphereMap c x)).re / 2) * S4StereographicMetric.conformalDensity x =
              coordinateTwoSquare V


open private a185ASDSixEqualsWedge from
  KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy
open private matrixOperator matrixOperator_read from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open private matrixReading from
  KnotHolonomy.ProofExecution20261113.OriginalStereographicCurvatureReadsItsActualFlatEnergy

private theorem matrixRead_conjTranspose (v : ASDAdjoint.AdjointModel) :
    (matrixRead v).conjTranspose = -matrixRead v := by
  apply matrixOperator.injective
  change matrixOperator ((matrixRead v).conjTranspose) = matrixOperator (-matrixRead v)
  calc
    matrixOperator ((matrixRead v).conjTranspose) = star (matrixOperator (matrixRead v)) :=
      map_star matrixOperator (matrixRead v)
    _ = -(matrixOperator (matrixRead v)) := by
      rw [matrixOperator_read]
      exact v.property.1
    _ = matrixOperator (-matrixRead v) := (map_neg matrixOperator (matrixRead v)).symm

private theorem matrix_rows_of_flat_asd
    (K : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (V : Fin 4 → Fin 4 → ASDAdjoint.AdjointModel)
    (hRead : ∀ i j, K i j = matrixRead (V i j))
    (hSwap : ∀ i j, V j i = -V i j)
    (hPairs : ∀ q : Fin 6,
      V (ASDGeometry.pairFirst q) (ASDGeometry.pairSecond q) +
      V (ASDGeometry.pairFirst (ASDGeometry.complementaryPair q))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair q)) = 0) :
    (∀ i j, (K i j).conjTranspose = -K i j) ∧
    (K 2 3 = -K 0 1 ∧ K 1 3 = K 0 2 ∧ K 1 2 = -K 0 3) := by
  have h23 : V 2 3 = -V 0 1 := eq_neg_of_add_eq_zero_right (hPairs 0)
  have h31 : V 3 1 = -V 0 2 := eq_neg_of_add_eq_zero_right (hPairs 1)
  have h12 : V 1 2 = -V 0 3 := eq_neg_of_add_eq_zero_right (hPairs 2)
  have h13 : V 1 3 = V 0 2 := neg_injective ((hSwap 1 3).symm.trans h31)
  have hNeg (v : ASDAdjoint.AdjointModel) : matrixRead (-v) = -matrixRead v :=
    map_neg matrixReading v
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · simpa only [hRead] using matrixRead_conjTranspose (V i j)
  · simp only [hRead, h23, hNeg]
  · simp only [hRead, h13]
  · simp only [hRead, h12, hNeg]

/-- The original intrinsic wedge on either chart reads the same pointwise
physical density as the original flat coordinate curvature. -/
theorem the_same_atlas_wedge_reads_its_actual_flat_two_chart_density :
    ExpectedWholeB2593.{v} := by
  dsimp only [ExpectedWholeB2593]
  intro ι N Z sm trans a A hA hC AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm
    hSameA hTransition hLocal domain C hOpen hSmooth hMaps hASD hForm
    wedgeForm up hWedge hDensity c anchor x hxDomain
  obtain ⟨hp, hRows⟩ :=
    S4SameReconstructedAtlasReadsItsActualStereographicEnergy.the_same_reconstructed_atlas_reads_its_actual_stereographic_energy.{v}
      ι N Z sm trans a A hA hC AZ hFiber hTopology hBundle hReal hNorm hHerm hRealNorm
      hSameA hTransition hLocal domain C hOpen hSmooth hMaps hASD hForm c anchor x hxDomain
  obtain ⟨_, hRead, hSwap, hSix⟩ := hRows hp
  refine ⟨hp, ?_⟩
  let i := Z.indexAt anchor
  let p := sphereMap c x
  let e := S4StereographicMetric.nativeFrame c x
  let L := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors N A hA hC anchor p hp
  let K := fun j l : Fin 4 =>
    L (exteriorPower.ιMulti ℝ 2 ![nativeTangent c x (basis j), nativeTangent c x (basis l)])
  let Kround := fun j l : Fin 4 => L (exteriorPower.ιMulti ℝ 2 ![e j, e l])
  let V := fun j l => curvatureRow (fun k => C c i k x)
    (fun k m => fderiv ℝ (C c i m) x (basis k)) j l
  obtain ⟨hSkew, hFlat⟩ := matrix_rows_of_flat_asd K V hRead hSwap (hASD c i x hxDomain)
  obtain ⟨_, h23, h13, h12, _⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_same_native_stereographic_asd_rows_transport_to_its_round_unit_frame.{0}
      N A hA hC c x anchor hp hSkew hFlat
  have hVolume : S4OutwardRoundVolume.outwardRoundVolume p e = 1 :=
    (KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_same_two_stereographic_native_frames_read_the_positive_unit_round_volume c x).1
  have hDens := hDensity p e
  rw [hVolume, Complex.ofReal_one, one_mul] at hDens
  have hWedgeRead : up p = (2 : ℂ) * Matrix.trace
      (Kround 0 1 * Kround 2 3 - Kround 0 2 * Kround 1 3 + Kround 0 3 * Kround 1 2) :=
    hDens.symm.trans (hWedge anchor p hp e)
  have hRound : (up p).re / 2 = physicalSixPair Kround := by
    rw [hWedgeRead]
    exact (a185ASDSixEqualsWedge Kround h23 h13 h12).symm
  have hScale : physicalSixPair Kround * S4StereographicMetric.conformalDensity x =
      physicalSixPair K :=
    (KnotHolonomy.ProofExecution20261113.OriginalNativeSphereCurvatureHasItsSamePhysicalEnergy.the_actual_native_bivector_curvature_scales_in_the_same_positive_stereographic_frame.{0}
      N A hA hC c x anchor hp).2
  change (up p).re / 2 * S4StereographicMetric.conformalDensity x = coordinateTwoSquare V
  rw [hRound, hScale]
  exact hSix

end KnotHolonomy.ProofExecution20261113.S4SameAtlasWedgeReadsItsActualFlatTwoChartDensity
