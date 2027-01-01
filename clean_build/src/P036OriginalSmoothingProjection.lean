import P036OriginalCoefficientSmoothing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07ProjectionBounds

/-! Literal full-chart genuine projection of the original E03 approximants.
These are actual tensor fields made from the adopted native coefficient
readouts, the original finite tensor decoder, and the genuine native Hodge
projection. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalSmoothingProjection
open NativeCompactMultipliers NativeInvariantSmoothing
open P036OriginalCoefficientSmoothing
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)

/-- The literal alternating-to-ordered inclusion also preserves the same
chosen compact chart stage. -/
def orderedStage {q : ℕ} (Ra : NativeAlternatingTensorData A V B q)
    (Ro : NativeOrderedTensorData A V B q) (i : A.Chart) (K : Set A.Model)
    (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K) :
    NativeCompactTestStages.nativeChartStage Ro.toNativeLinearTransport i K := by
  refine ⟨NativeTargetJets.alternatingCoreToOrdered Ra Ro a.val, ?_⟩
  constructor
  · intro x hx
    change (a.val.val i x).toContinuousMultilinearMap = 0
    rw [a.property.1 x hx]
    rfl
  · intro j y hy hxy
    change (a.val.val j y).toContinuousMultilinearMap = 0
    rw [a.property.2 j y hy hxy]
    rfl

@[simp] theorem orderedStage_value {q : ℕ}
    (Ra : NativeAlternatingTensorData A V B q)
    (Ro : NativeOrderedTensorData A V B q) (i : A.Chart) (K : Set A.Model)
    (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (j : A.Chart) (x : A.Model) :
    (orderedStage A V B Ra Ro i K a).val.val j x =
      (a.val.val j x).toContinuousMultilinearMap := rfl

/-- The original finite decoder reconstructs the same alternating tensor. -/
theorem coefficient_reconstruct {q : ℕ} (i : A.Chart)
    (T : NativeAlternating A.dimension q (V i)) :
    (∑ k : Fin q → Fin A.dimension,
      nativeCoefficientSlotDecoder A V B q i k
        (Geometry.GG37.nativeColour A V B i
          (T (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (k j))))) = T := by
  rw [nativeCoefficientSlotDecoder_sum]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  exact nativeTensorCoefficient_reconstruct A V B q i T

/-- Evaluation in the original colour frame, after literal ordered inclusion. -/
def alternatingColourReadout {q : ℕ} (i : A.Chart) (w : Fin q → A.Model) :
    NativeAlternating A.dimension q (V i) →L[ℝ] NativeE 3 :=
  (NativeCompactTestStages.nativeColourReadout B i w).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

/-- A single actual colour-coefficient block of the genuine Hodge projector. -/
def genuineProjectionBlock (H : NativeHodgeTwoData A V) (i : A.Chart)
    (k : Fin 2 → Fin A.dimension) (w : Fin 2 → A.Model) (x : A.Model) :
    NativeE 3 →L[ℝ] NativeE 3 :=
  (alternatingColourReadout A V B i w).comp
    ((nativeSelfDualProjectionCLM A V H i x).comp
      (nativeCoefficientSlotDecoder A V B 2 i k))

theorem genuineProjectionBlock_smooth (H : NativeHodgeTwoData A V) (i : A.Chart)
    (k : Fin 2 → Fin A.dimension) (w : Fin 2 → A.Model) :
    ContDiffOn ℝ ∞ (genuineProjectionBlock A V B H i k w) (A.domain i) := by
  exact contDiffOn_const.clm_comp
    ((nativeSelfDualProjectionCLM_smooth A V H i).clm_comp contDiffOn_const)

/-- Summing the actual matrix blocks is exactly the genuine projector on the
same original tensor; no independent projection matrix is assumed. -/
theorem genuineProjectionBlock_sum (H : NativeHodgeTwoData A V) (i : A.Chart)
    (w : Fin 2 → A.Model) (x : A.Model)
    (T : NativeAlternating A.dimension 2 (V i)) :
    (∑ k : Fin 2 → Fin A.dimension,
      genuineProjectionBlock A V B H i k w x
        (Geometry.GG37.nativeColour A V B i
          (T (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (k j))))) =
      alternatingColourReadout A V B i w (nativeSelfDualProjection A V H i x T) := by
  simp only [genuineProjectionBlock, ContinuousLinearMap.comp_apply]
  rw [← map_sum, ← map_sum, coefficient_reconstruct]
  rfl

/-- Decode every original E03 coefficient of one compact chart stage. -/
def nativeDiagonalTensor {q : ℕ} (Ra : NativeAlternatingTensorData A V B q)
    (Ro : NativeOrderedTensorData A V B q) (i : A.Chart)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (j : ℕ) (x : A.Model) : NativeAlternating A.dimension q (V i) :=
  ∑ k : Fin q → Fin A.dimension,
    nativeCoefficientSlotDecoder A V B q i k
      (schwartzReadout A.dimension 3 m
        (nativeCoefficientDiagonal Ro i
          (fun l => EuclideanSpace.basisFun (Fin A.dimension) ℝ (k l)) 1 K hK hKU m
          (orderedStage A V B Ra Ro i K a) j) x)

theorem nativeDiagonalTensor_smooth {q : ℕ} (Ra : NativeAlternatingTensorData A V B q)
    (Ro : NativeOrderedTensorData A V B q) (i : A.Chart)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (j : ℕ) : ContDiff ℝ ∞ (nativeDiagonalTensor A V B Ra Ro i K hK hKU m a j) := by
  classical
  apply ContDiff.sum
  intro k hk
  exact (nativeCoefficientSlotDecoder A V B q i k).contDiff.comp
    ((schwartzReadout A.dimension 3 m
      (nativeCoefficientDiagonal Ro i
        (fun l => EuclideanSpace.basisFun (Fin A.dimension) ℝ (k l)) 1 K hK hKU m
        (orderedStage A V B Ra Ro i K a) j)).smooth ⊤)

/-- The actual E03 -> compact cutoff -> E07 finite deck average -> genuine
Hodge projection chain, defined on the entire uniformizer. -/
def genuineDiagonal (H : NativeHodgeTwoData A V)
    (Ra : NativeAlternatingTensorData A V B 2) (Ro : NativeOrderedTensorData A V B 2)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) : A.Model → NativeAlternating A.dimension 2 (V i) :=
  nativeGenuineTensorAverageZero A V B H Ra i
    (fun x => rho x • nativeDiagonalTensor A V B Ra Ro i K hK hKU m a j x)

theorem genuineDiagonal_smooth (H : NativeHodgeTwoData A V)
    (Ra : NativeAlternatingTensorData A V B 2) (Ro : NativeOrderedTensorData A V B 2)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (hrho : ContDiff ℝ ∞ rho) (j : ℕ) :
    ContDiffOn ℝ ∞ (genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j) (A.domain i) :=
  nativeGenuineTensorAverageZero_smooth A V B H Ra i _
    (hrho.smul (nativeDiagonalTensor_smooth A V B Ra Ro i K hK hKU m a j)).contDiffOn

/-- Genuine self-duality is produced at every full-chart point. -/
theorem genuineDiagonal_star (H : NativeHodgeTwoData A V)
    (Ra : NativeAlternatingTensorData A V B 2) (Ro : NativeOrderedTensorData A V B 2)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) (x : A.Model) (hx : x ∈ A.domain i) :
    H.star i x (genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j x) =
      genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j x :=
  nativeGenuineTensorAverageZero_fixed A V B H Ra i _ x hx

/-- E07 supplies actual finite deck equivariance of the new approximant. -/
theorem genuineDiagonal_deck (H : NativeHodgeTwoData A V)
    (Ra : NativeAlternatingTensorData A V B 2) (Ro : NativeOrderedTensorData A V B 2)
    (hH : NativeHodgeTwoLaws A V B Ra H)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j (A.deck i g x) =
      Ra.deck i g x (genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j x) :=
  nativeGenuineTensorAverageZero_deck A V B H Ra hH i _ g x hx

/-- The physical support of the averaged projected approximant is produced
from the one chosen scalar cutoff, uniformly in the approximation index. -/
theorem genuineDiagonal_support_image (H : NativeHodgeTwoData A V)
    (Ra : NativeAlternatingTensorData A V B 2) (Ro : NativeOrderedTensorData A V B 2)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) (x : A.Model) (hx : x ∈ A.domain i)
    (hp : A.projection i x ∉ A.projection i '' tsupport rho) :
    genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j x = 0 := by
  apply nativeGenuineTensorAverageZero_support A V B H Ra i
    (fun y => rho y • nativeDiagonalTensor A V B Ra Ro i K hK hKU m a j y)
    (A.projection i '' tsupport rho) _ x hx hp
  intro y hy hp
  have hrho : rho y = 0 := by
    by_contra h
    exact hp ⟨y, subset_closure h, rfl⟩
  simp only [hrho, zero_smul]

theorem genuineDiagonal_outside (H : NativeHodgeTwoData A V)
    (Ra : NativeAlternatingTensorData A V B 2) (Ro : NativeOrderedTensorData A V B 2)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) (x : A.Model) (hx : x ∉ A.domain i) :
    genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j x = 0 := by
  exact if_neg hx

/-- The finite actual deck orbit of a compact chart set. -/
def deckOrbitSupport (i : A.Chart) (C : Set A.Model) : Set A.Model :=
  ⋃ g : ZMod (A.order i), A.deck i g '' C

theorem deckOrbitSupport_compact (i : A.Chart) (C : Set A.Model)
    (hC : IsCompact C) (hCU : C ⊆ A.domain i) :
    IsCompact (deckOrbitSupport A i C) := by
  letI : NeZero (A.order i) := ⟨Nat.ne_of_gt (A.order_pos i)⟩
  exact isCompact_iUnion (fun g =>
    hC.image_of_continuousOn ((A.deck_smooth i g).continuousOn.mono hCU))

theorem deckOrbitSupport_subset (i : A.Chart) (C : Set A.Model)
    (hCU : C ⊆ A.domain i) : deckOrbitSupport A i C ⊆ A.domain i := by
  intro x hx
  obtain ⟨g,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
  exact A.deck_mem i g y (hCU hy)

/-- One compact set inside the full chart supports every actual smoothed,
averaged, genuinely projected field. This is the local globalization input. -/
theorem genuineDiagonal_tsupport (H : NativeHodgeTwoData A V)
    (Ra : NativeAlternatingTensorData A V B 2) (Ro : NativeOrderedTensorData A V B 2)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (hrhoK : HasCompactSupport rho)
    (hrhoU : tsupport rho ⊆ A.domain i) (j : ℕ) :
    tsupport (genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j) ⊆
      deckOrbitSupport A i (tsupport rho) := by
  apply closure_minimal _ (deckOrbitSupport_compact A i (tsupport rho) hrhoK hrhoU).isClosed
  intro x hx
  change genuineDiagonal A V B H Ra Ro i K hK hKU m a rho j x ≠ 0 at hx
  have hxu : x ∈ A.domain i := by
    by_contra h
    exact hx (genuineDiagonal_outside A V B H Ra Ro i K hK hKU m a rho j x h)
  have hpx : A.projection i x ∈ A.projection i '' tsupport rho := by
    by_contra h
    exact hx (genuineDiagonal_support_image A V B H Ra Ro i K hK hKU m a rho j x hxu h)
  obtain ⟨y,hy,hpy⟩ := hpx
  obtain ⟨g,hg⟩ := (A.projection_fibres i y x (hrhoU hy) hxu).mp hpy
  exact Set.mem_iUnion.mpr ⟨g,y,hy,hg⟩

/-- A compactly supported, globally smooth coefficient block of the actual
genuine projector, extended by zero outside the full uniformizer. -/
def compactProjectionBlock (H : NativeHodgeTwoData A V) (i : A.Chart)
    (k : Fin 2 → Fin A.dimension) (w : Fin 2 → A.Model)
    (rho : A.Model → ℝ) (x : A.Model) : NativeE 3 →L[ℝ] NativeE 3 := by
  classical
  exact if x ∈ A.domain i then rho x • genuineProjectionBlock A V B H i k w x else 0

theorem compactProjectionBlock_off (H : NativeHodgeTwoData A V) (i : A.Chart)
    (k : Fin 2 → Fin A.dimension) (w : Fin 2 → A.Model)
    (rho : A.Model → ℝ) (x : A.Model) (hx : x ∉ tsupport rho) :
    compactProjectionBlock A V B H i k w rho x = 0 := by
  classical
  have hz : rho x = 0 := by
    by_contra h
    exact hx (subset_closure h)
  by_cases hu : x ∈ A.domain i
  · rw [compactProjectionBlock, if_pos hu, hz]
    exact _root_.zero_smul ℝ (genuineProjectionBlock A V B H i k w x)
  · exact if_neg hu

theorem compactProjectionBlock_tsupport (H : NativeHodgeTwoData A V) (i : A.Chart)
    (k : Fin 2 → Fin A.dimension) (w : Fin 2 → A.Model) (rho : A.Model → ℝ) :
    tsupport (compactProjectionBlock A V B H i k w rho) ⊆ tsupport rho := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hrho
  exact hx (compactProjectionBlock_off A V B H i k w rho x hrho)

theorem compactProjectionBlock_smooth (H : NativeHodgeTwoData A V) (i : A.Chart)
    (k : Fin 2 → Fin A.dimension) (w : Fin 2 → A.Model)
    (rho : A.Model → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ A.domain i) :
    ContDiff ℝ ∞ (compactProjectionBlock A V B H i k w rho) := by
  apply NativeCompactTestStages.contDiff_of_compact_inside
    (A.domain_open i) hrhoK hrhoU
    (compactProjectionBlock A V B H i k w rho)
  · exact (hrho.contDiffOn.smul (genuineProjectionBlock_smooth A V B H i k w)).congr
      (fun x hx => by simp [compactProjectionBlock, hx])
  · exact compactProjectionBlock_off A V B H i k w rho

/-- Each summand of the actual compact genuine projection converges in all
finite derivative slots; every matrix hypothesis is constructed above. -/
theorem genuineProjection_coefficient_allJets_tendsto
    (H : NativeHodgeTwoData A V)
    (Ra : NativeAlternatingTensorData A V B 2) (Ro : NativeOrderedTensorData A V B 2)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ A.domain i)
    (k : Fin 2 → Fin A.dimension) (w : Fin 2 → A.Model) :
    Tendsto
      (fun j => completedMatrixCLM A.dimension 3 3 m (tsupport rho) hrhoK
        (compactProjectionBlock A V B H i k w rho)
        (compactProjectionBlock_tsupport A V B H i k w rho)
        ((compactProjectionBlock_smooth A V B H i k w rho hrho hrhoK hrhoU).of_le
          (by exact_mod_cast le_top))
        (nativeCoefficientDiagonal Ro i
          (fun l => EuclideanSpace.basisFun (Fin A.dimension) ℝ (k l)) 1 K hK hKU m
          (orderedStage A V B Ra Ro i K a) j : SchwartzGraphCompletion A.dimension 3 m))
      atTop
      (𝓝 (completedMatrixCLM A.dimension 3 3 m (tsupport rho) hrhoK
        (compactProjectionBlock A V B H i k w rho)
        (compactProjectionBlock_tsupport A V B H i k w rho)
        ((compactProjectionBlock_smooth A V B H i k w rho hrho hrhoK hrhoU).of_le
          (by exact_mod_cast le_top))
        (NativeChartWeakJets.coefficientGraphCompletion Ro i
          (fun l => EuclideanSpace.basisFun (Fin A.dimension) ℝ (k l)) 1 K hK hKU m
          (orderedStage A V B Ra Ro i K a)))) :=
  nativeCoefficientDiagonal_matrix_tendsto Ro i _ 1 K hK hKU m
    (orderedStage A V B Ra Ro i K a) 3 (tsupport rho) hrhoK _ _ _

#print axioms coefficient_reconstruct
#print axioms genuineProjectionBlock_sum
#print axioms genuineDiagonal_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalSmoothingProjection
