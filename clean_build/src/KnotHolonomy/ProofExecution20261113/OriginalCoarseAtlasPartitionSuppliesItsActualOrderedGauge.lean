import KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasHasItsActualOrderedSmoothGauges
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Set Filter Manifold
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasPartitionSuppliesItsActualOrderedGauge

universe u

def ExpectedWholeB2692 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let A := ASDAdjoint.AdjointModel
  let V := SU2Model
  let Op := V →L[ℂ] V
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
    (frame frameInv : I → I → E → Op),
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
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ F i → H i (t,x) = c i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem the_same_coarse_atlas_partition_supplies_its_actual_ordered_gauge : ExpectedWholeB2692.{u} := by
  classical
  delta ExpectedWholeB2692
  intro E A V Op toOp twoDet SU M _ _ _ _ _ I _ physicalCore physicalCover fromChart
    hCoreCompact hCoverOpen hCover K U Z F retract log cartan χ η overlap rechart changeFrame
    radius ε original c firstLine frame frameInv
    hFrom hFromCore hIntoOverlap hPhysicalRead
    hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
    hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
    hFirst hCartComm hSUc hOriginal hFrame
  obtain ⟨ρ, hSub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E)) hCoreCompact.isClosed
      physicalCover hCoverOpen hCover
  let weight (i j : I) (x : E) : ℝ := ρ j (fromChart i x)
  have hChartAt (i : I) (x : E) (hx : x ∈ U i) : ContinuousAt (fromChart i) x :=
    (hFrom i).continuousOn.continuousAt ((hSets i).2.1.mem_nhds hx)
  have hWeight (i j : I) :
      ContDiffOn ℝ ∞ (weight i j) (U i) ∧ tsupport (weight i j) ∩ U i ⊆ overlap i j := by
    refine ⟨((ρ j).contMDiff.comp_contMDiffOn (hFrom i)).contDiffOn, ?_⟩
    intro x hx
    apply hIntoOverlap i j x hx.2
    apply hSub j
    by_contra hOutside
    have hOutsideLocal : ∀ᶠ y in 𝓝 x, fromChart i y ∈ (tsupport (ρ j))ᶜ :=
      (hChartAt i x hx.2).eventually_mem ((isClosed_tsupport (ρ j)).isOpen_compl.mem_nhds hOutside)
    have hZero : weight i j =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hOutsideLocal] with y hy
      change ρ j (fromChart i y) = 0
      exact image_eq_zero_of_notMem_tsupport hy
    exact (notMem_tsupport_iff_eventuallyEq.mpr hZero) hx.1
  have hSumPhysical (p : M) (hp : p ∈ physicalCore) : (∑ j : I, ρ j p) = 1 :=
    ρ.sum_finsupport' p hp (Finset.subset_univ _)
  have hWeightOnCore (i : I) (x : E) (hx : x ∈ K i) :
      (∀ j, 0 ≤ weight i j x) ∧ (∑ j : I, weight i j x) = 1 :=
    ⟨fun j => ρ.nonneg j (fromChart i x), hSumPhysical _ (hFromCore i x hx)⟩
  have hSameWeight (i j k : I) (x : E) (hx : x ∈ K i) (ho : x ∈ overlap i j) :
      weight i k x = weight j k (rechart i j x) :=
    congrArg (fun p => ρ k p) (hPhysicalRead i j x hx ho).symm
  have hDerivative (i : I) (x : E) (hx : x ∈ U i) (hp : fromChart i x ∈ interior physicalCore) :
      (∑ j : I, fderiv ℝ (weight i j) x) = 0 := by
    have hNear : ∀ᶠ y in 𝓝 x, fromChart i y ∈ interior physicalCore :=
      (hChartAt i x hx).eventually_mem (isOpen_interior.mem_nhds hp)
    have hConst : (fun y => ∑ j : I, weight i j y) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      hNear.mono fun y hy => hSumPhysical _ (interior_subset hy)
    have hDiff (j : I) : DifferentiableAt ℝ (weight i j) x :=
      ((hWeight i j).1.contDiffAt ((hSets i).2.1.mem_nhds hx)).differentiableAt (by simp)
    calc
      _ = fderiv ℝ (fun y => ∑ j : I, weight i j y) x :=
        (fderiv_fun_sum (u := Finset.univ) (fun j _ => hDiff j)).symm
      _ = fderiv ℝ (fun _ : E => (1 : ℝ)) x := hConst.fderiv_eq
      _ = 0 := by rw [fderiv_const_apply]
  have hActive (i j : I) (x : E) (hw : weight i j x ≠ 0) :
      fromChart i x ∈ physicalCover j :=
    hSub j (subset_tsupport (ρ j) hw)
  obtain ⟨localSmooth, smooth, hGauge⟩ :=
    OriginalCoarseAtlasHasItsActualOrderedSmoothGauges.the_same_coarse_atlas_has_its_actual_ordered_smooth_gauges
      I K U Z F retract log cartan χ η overlap rechart changeFrame weight radius ε
      original c firstLine frame frameInv
      hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
      (fun i j => ⟨(hOverlap i j).1, (hOverlap i j).2.1, (hOverlap i j).2.2,
        (hWeight i j).1, (hWeight i j).2⟩)
      hWeightOnCore hRead hSameWeight
      (fun i j k x hx ho hw => hCocycle i j k x hx ho (hActive i k x hw))
      (fun i j z hz hw => hAxisTransport i j z hz (hActive i j z hw))
      (fun i j x hx hw => hOuterTransport i j x hx (hActive i j x hw))
      hε hεRadius hRadius hFirst hCartComm hSUc hOriginal hFrame
  exact ⟨ρ, localSmooth, smooth, hSub, hWeight, hWeightOnCore, hSameWeight, hDerivative, hGauge⟩

end KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasPartitionSuppliesItsActualOrderedGauge
