import KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasPartitionSuppliesItsActualOrderedGauge
import KnotHolonomy.ProofExecution20261113.OriginalMarkedOperatorGaugeHasItsActualMatrixAndLine
import KnotHolonomy.ProofExecution20261113.OriginalCoarseLogPathHasItsActualOrderedGauge

noncomputable section

open Set Filter Manifold
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Manifold Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasSuppliesItsActualCharacteristicGaugeReads

universe u

def ExpectedWholeB2698 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let A := ASDAdjoint.AdjointModel
  let V := SU2Model
  let Op := V →L[ℂ] V
  let Mat := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun j : Fin 2 => (EuclideanSpace.single j (1 : ℂ) : V)
  let toOp : A → Op := ASDAdjoint.AdjointFiber.toEnd V
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
  let SU := fun (g : Op) =>
    (∀ v w : V, inner ℂ (g v) (g w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (g v) (g w) = twoDet v w
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (I : Type) [Fintype I],
    ∀ (physicalCore : Set M) (physicalCover : I → Set M) (fromChart : I → E → M),
    IsCompact physicalCore → (∀ j, IsOpen (physicalCover j)) →
    physicalCore ⊆ ⋃ j, physicalCover j →
    ∀
    (K U Z F : I → Set E) (retract : I → E → E) (log : I → E → A)
    (cartan : I → A →L[ℝ] A) (χ η : I → E → ℝ)
    (overlap : I → I → Set E) (rechart : I → I → E → E)
    (changeFrame : I → I → E → A →L[ℝ] A)
    (radius ε : ℝ)
    (original : I → E → Op) (c firstLine : I → Op)
    (frame frameInv : I → I → E → Op)
    (Oaxis : I → Set E2) (axisEmbed : I → E2 → E),
    (∀ i, IsOpen (Oaxis i) ∧ MapsTo (axisEmbed i) (Oaxis i) (Z i) ∧
      ContDiffOn ℝ ∞ (axisEmbed i) (Oaxis i)) →
    (∀ i, ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fromChart i) (U i)) →
    (∀ i x, x ∈ K i → fromChart i x ∈ physicalCore) →
    (∀ i j x, x ∈ U i → fromChart i x ∈ physicalCover j → x ∈ overlap i j) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      fromChart j (rechart i j x) = fromChart i x) →
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i ∧ Z i ⊆ K i ∧ F i ⊆ K i) →
    (∀ i, ContinuousOn (log i) (U i) ∧ ContDiff ℝ ∞ (retract i) ∧
      ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i z, z ∈ Z i → retract i z = z ∧ χ i z = 1) →
    (∀ i x, x ∈ K i → χ i x ≠ 0 → retract i x ∈ Z i) →
    (∀ i x, x ∈ K i → 0 ≤ χ i x ∧ χ i x ≤ 1 ∧ 0 ≤ η i x ∧ η i x ≤ 1) →
    (∀ i x, x ∈ F i → η i x = 0) →
    (∀ i x, x ∈ K i → η i x • log i x = log i x) →
    (∀ i a, cartan i (cartan i a) = cartan i a) →
    (∀ i z, z ∈ Z i → cartan i (log i z) = log i z) →
    (∀ i j, IsOpen (overlap i j) ∧ ContDiffOn ℝ ∞ (rechart i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (changeFrame i j) (overlap i j)) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      rechart i j x ∈ K j ∧
      changeFrame i j x (log j (rechart i j x)) = log i x ∧
      ∀ a : A, ‖changeFrame i j x a‖ = ‖a‖) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j → fromChart i x ∈ physicalCover k →
      rechart j k (rechart i j x) = rechart i k x ∧
      (changeFrame i j x).comp (changeFrame j k (rechart i j x)) = changeFrame i k x) →
    (∀ i j z, z ∈ Z i → fromChart i z ∈ physicalCover j → rechart i j z ∈ Z j ∧
      ∀ a : A, cartan i (changeFrame i j z a) = changeFrame i j z (cartan j a)) →
    (∀ i j x, x ∈ F i → fromChart i x ∈ physicalCover j → rechart i j x ∈ F j) →
    0 < ε → ε ≤ radius / 2 → (∀ i x, x ∈ K i → ‖log i x‖ ≤ radius / 2) →
    (∀ i v, firstLine i v = EuclideanSpace.single (0 : Fin 2) (v 0)) →
    (∀ i a, cartan i a = a → Commute (firstLine i) (toOp a)) →
    (∀ i, SU (c i) ∧ Commute (firstLine i) (c i)) →
    (∀ i x, x ∈ K i → original i x = c i * NormedSpace.exp (toOp (log i x))) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      SU (frame i j x) ∧ frame i j x * frameInv i j x = 1 ∧
      frameInv i j x * frame i j x = 1 ∧
      SemiconjBy (frame i j x) (c j) (c i) ∧
      ∀ a, SemiconjBy (frame i j x) (toOp a) (toOp (changeFrame i j x a))) →
    ∃ (ρ : SmoothPartitionOfUnity I (𝓘(ℝ, E)) M physicalCore)
      (localSmooth smooth : I → E → A),
      ρ.IsSubordinate physicalCover ∧
      let weight := fun i j x => ρ j (fromChart i x)
      (∀ i j, ContDiffOn ℝ ∞ (weight i j) (U i) ∧
        tsupport (weight i j) ∩ U i ⊆ overlap i j) ∧
      (∀ i x, x ∈ K i → (∀ j, 0 ≤ weight i j x) ∧ (∑ j : I, weight i j x) = 1) ∧
      (∀ i j k x, x ∈ K i → x ∈ overlap i j →
        weight i k x = weight j k (rechart i j x)) ∧
      (∀ i x, x ∈ U i → fromChart i x ∈ interior physicalCore →
        (∑ j : I, fderiv ℝ (weight i j) x) = 0) ∧
      (∀ i, ContDiff ℝ ∞ (localSmooth i)) ∧
      (∀ i x, smooth i x =
        ∑ j : I, weight i j x • changeFrame i j x (localSmooth j (rechart i j x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (smooth i) (U i)) ∧
      (∀ i x, x ∈ K i → ‖smooth i x - log i x‖ < ε) ∧
      let path := fun i (p : ℝ × E) => (1 - p.1) • log i p.2 + p.1 • smooth i p.2
      let H := fun i (p : ℝ × E) => c i * NormedSpace.exp (toOp (path i p))
      let smoothGauge := fun i x => c i * NormedSpace.exp (toOp (smooth i x))
      (∀ i, ContDiffOn ℝ ∞ (smoothGauge i) (U i)) ∧
      (∀ i, ContinuousOn (H i) (Icc (0 : ℝ) 1 ×ˢ K i)) ∧
      (∀ i x, x ∈ K i → H i (0, x) = original i x ∧ H i (1, x) = smoothGauge i x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ K i → SU (H i (t,x)) ∧ ‖path i (t,x)‖ < radius) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j x, x ∈ K i → x ∈ overlap i j →
        H i (t,x) = frame i j x * H j (t,rechart i j x) * frameInv i j x) ∧
      (∀ i j x, x ∈ K i → x ∈ overlap i j →
        smoothGauge i x = frame i j x * smoothGauge j (rechart i j x) * frameInv i j x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Z i →
        Commute (firstLine i) (H i (t,z)) ∧
        ∀ v : V, H i (t,z) (EuclideanSpace.single (0 : Fin 2) (v 0)) =
          EuclideanSpace.single (0 : Fin 2) ((H i (t,z)) v 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ F i → H i (t,x) = c i) ∧
      (∀ i x, SU (smoothGauge i x)) ∧
      ∃ (matrix : Op →L[ℝ] Mat) (axisPhase : I → E2 → Circle),
        (∀ f i j, matrix f i j = f (b j) i) ∧
        matrix 1 = 1 ∧ (∀ f g : Op, matrix (f * g) = matrix f * matrix g) ∧
        let g := fun i x => matrix (smoothGauge i x)
        let h := fun i x => (g i x)ᴴ
        (∀ i, ContDiffOn ℝ ∞ (g i) (U i) ∧ ContDiffOn ℝ ∞ (h i) (U i) ∧
          ∀ x ∈ U i, g i x * h i x = 1 ∧ h i x * g i x = 1 ∧ (g i x).det = 1) ∧
        (∀ i j x, x ∈ K i → x ∈ overlap i j →
          g i x = matrix (frame i j x) * g j (rechart i j x) * matrix (frameInv i j x)) ∧
        (∀ i x, x ∈ F i → g i x = matrix (c i)) ∧
        ∀ i, ContDiffOn ℝ ∞ (fun z => (axisPhase i z : ℂ)) (Oaxis i) ∧
          (∀ z ∈ Oaxis i,
            (axisPhase i z : ℂ) = g i (axisEmbed i z) 0 0 ∧
            g i (axisEmbed i z) = Matrix.diagonal ![(axisPhase i z : ℂ), (axisPhase i z : ℂ)⁻¹]) ∧
          (∀ z ∈ Oaxis i, ∀ w : E2, fderiv ℝ (fun y => (axisPhase i y : ℂ)) z w =
            fderiv ℝ (fun y => g i (axisEmbed i y) 0 0) z w) ∧
          ∀ z ∈ Oaxis i, axisEmbed i z ∈ F i → (axisPhase i z : ℂ) = matrix (c i) 0 0

open private actual_exp_su su_operator_mul from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseLogPathHasItsActualOrderedGauge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem the_same_coarse_atlas_supplies_its_actual_characteristic_gauge_reads : ExpectedWholeB2698.{u} := by
  classical
  delta ExpectedWholeB2698
  intro E E2 A V Op Mat b toOp twoDet SU M _ _ _ _ _ I _ physicalCore physicalCover fromChart
    hCoreCompact hCoverOpen hCover K U Z F retract log cartan χ η overlap rechart changeFrame
    radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxisGeom
    hFrom hFromCore hIntoOverlap hPhysicalRead
    hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
    hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
    hFirst hCartComm hSUc hOriginal hFrame
  obtain ⟨ρ, localSmooth, smooth, hSub, hWeight, hPartition, hSame, hDerivative,
      hLocal, hSmoothSum, hSmooth, hNear, hGaugeSmooth, hHCont, hEnds, hBound,
      hHGlue, hGaugeGlue, hAxis, hOuter⟩ :=
    OriginalCoarseAtlasPartitionSuppliesItsActualOrderedGauge.the_same_coarse_atlas_partition_supplies_its_actual_ordered_gauge.{u}
      M I physicalCore physicalCover fromChart hCoreCompact hCoverOpen hCover
      K U Z F retract log cartan χ η overlap rechart changeFrame radius ε
      original c firstLine frame frameInv hFrom hFromCore hIntoOverlap hPhysicalRead
      hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
      hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
      hFirst hCartComm hSUc hOriginal hFrame
  let path (i : I) (p : ℝ × E) : A := (1 - p.1) • log i p.2 + p.1 • smooth i p.2
  let H (i : I) (p : ℝ × E) : Op := c i * NormedSpace.exp (toOp (path i p))
  let smoothGauge (i : I) (x : E) : Op := c i * NormedSpace.exp (toOp (smooth i x))
  have hSpecial (i : I) (x : E) : SU (smoothGauge i x) :=
    su_operator_mul (hSUc i).1 (actual_exp_su (smooth i x))
  refine ⟨ρ, localSmooth, smooth, hSub, hWeight, hPartition, hSame, hDerivative,
    hLocal, hSmoothSum, hSmooth, hNear, hGaugeSmooth, hHCont, hEnds, hBound, hHGlue,
    hGaugeGlue, hAxis, hOuter, hSpecial, ?_⟩
  have hOne : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hAtOne (i : I) (x : E) (hx : x ∈ K i) :
      H i (1, x) = smoothGauge i x :=
    (hEnds i x hx).2
  have hAxisMap (i : I) : MapsTo (axisEmbed i) (Oaxis i) (U i) :=
    fun _ hz => (hSets i).2.2.1 ((hSets i).2.2.2.1 ((hAxisGeom i).2.1 hz))
  have hFout (i : I) : F i ⊆ U i := (hSets i).2.2.2.2.trans (hSets i).2.2.1
  have hAxisCommute (i : I) (z : E2) (hz : z ∈ Oaxis i) :
      Commute (firstLine i) (smoothGauge i (axisEmbed i z)) := by
    have hzAxis : axisEmbed i z ∈ Z i := (hAxisGeom i).2.1 hz
    have hzCore : axisEmbed i z ∈ K i := (hSets i).2.2.2.1 hzAxis
    rw [← hAtOne i _ hzCore]
    exact (hAxis 1 hOne i _ hzAxis).1
  have hOutside (i : I) (x : E) (hx : x ∈ F i) : smoothGauge i x = c i :=
    (hAtOne i x ((hSets i).2.2.2.2 hx)).symm.trans (hOuter 1 hOne i x hx)
  obtain ⟨matrix, hEntry, hMatrixOne, hMul, _, hReadGauge⟩ :=
    OriginalMarkedOperatorGaugeHasItsActualMatrixAndLine.the_same_marked_operator_gauge_has_its_actual_matrix_and_line
  have hEach (i : I) :=
    hReadGauge (U i) (Oaxis i) (F i) (axisEmbed i) (smoothGauge i) (c i) (firstLine i)
      (hSets i).2.1 (hAxisGeom i).1 (hFout i) (hAxisMap i) (hAxisGeom i).2.2 (hGaugeSmooth i)
      (fun x _ => hSpecial i x) (hFirst i) (hAxisCommute i) (hOutside i)
  let axisPhase (i : I) : E2 → Circle := Classical.choose (hEach i).2.2.2.2
  refine ⟨matrix, axisPhase, hEntry, hMatrixOne, hMul, ?_, ?_, ?_, ?_⟩
  · exact fun i => ⟨(hEach i).1, (hEach i).2.1, (hEach i).2.2.1⟩
  · intro i j x hx ho
    change matrix (smoothGauge i x) =
      matrix (frame i j x) * matrix (smoothGauge j (rechart i j x)) * matrix (frameInv i j x)
    have hG : smoothGauge i x = frame i j x * smoothGauge j (rechart i j x) * frameInv i j x :=
      hGaugeGlue i j x hx ho
    rw [hG, hMul, hMul]
  · exact fun i => (hEach i).2.2.2.1
  · exact fun i => Classical.choose_spec (hEach i).2.2.2.2

end KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasSuppliesItsActualCharacteristicGaugeReads
