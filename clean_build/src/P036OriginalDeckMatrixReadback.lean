import P036OriginalNativeDeckMatrices
import P036OriginalScalarSmoothing
import P036OriginalSmoothingSourceLimit

/-! Exact finite matrix formulas for the original scalar and genuine
two-form averaging chains. These equalities identify the matrices used in
the graph convergence proof with the actual E07 operations pointwise on
the entire native chart, including its axis and its zero extension. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalDeckMatrixReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeInvariantSmoothing
open P036OriginalCoefficientSmoothing P036OriginalSmoothingProjection P036OriginalScalarSmoothing
open KnotHolonomy.P036OriginalNativeDeckMatrices
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable [T2Space (Completion.Ambient d)]
variable (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S))
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)
variable (i : OriginalNativeChart S)
attribute [local instance] Classical.propDecidable
local instance : NeZero (originalNativeOrder S i) :=
  ⟨Nat.ne_of_gt ((originalNativeAtlas S).order_pos i)⟩

def decodedTensor (f : (Fin 2 → Fin 4) → NativeE 4 → NativeE 3) (x : NativeE 4) :
    NativeAlternating 4 2 ASDAdjoint.AdjointModel :=
  ∑ k, nativeCoefficientSlotDecoder (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2 i k (f k x)

private theorem finite_matrix_sum_readback {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℝ) (r : ι → ℝ)
    (read : NativeAlternating 4 2 ASDAdjoint.AdjointModel →L[ℝ] NativeE 3)
    (proj : NativeAlternating 4 2 ASDAdjoint.AdjointModel →L[ℝ]
      NativeAlternating 4 2 ASDAdjoint.AdjointModel)
    (deck : ι → NativeAlternating 4 2 ASDAdjoint.AdjointModel →L[ℝ]
      NativeAlternating 4 2 ASDAdjoint.AdjointModel)
    (decode : κ → NativeE 3 →L[ℝ] NativeAlternating 4 2 ASDAdjoint.AdjointModel)
    (f : ι → κ → NativeE 3) :
    (∑ g, ∑ k, (c * r g) • read (proj (deck g (decode k (f g k))))) =
      read (proj (c • ∑ g, deck g (r g • ∑ k, decode k (f g k)))) := by
  simp only [map_smul, map_sum, Finset.smul_sum, smul_smul]

theorem genuineDeckMatrix_readback (w : Fin 2 → NativeE 4)
    (rho : NativeE 4 → ℝ) (f : (Fin 2 → Fin 4) → NativeE 4 → NativeE 3)
    (x : NativeE 4) :
    (∑ g : ZMod (originalNativeOrder S i), ∑ k : Fin 2 → Fin 4,
      genuineDeckBlock S H i g k w rho x (f k (originalNativeDeck S i g x))) =
      alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i w
        (nativeGenuineTensorAverageZero (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) H Ra i
          (fun y => rho y • decodedTensor S i f y) x) := by
  classical
  letI : NeZero (originalNativeOrder S i) :=
    ⟨Nat.ne_of_gt ((originalNativeAtlas S).order_pos i)⟩
  by_cases hx : x ∈ originalNativeDomain S i
  · have hxA : x ∈ (originalNativeAtlas S).domain i := hx
    have hd (g : ZMod (originalNativeOrder S i)) :
        Ra.deck i (-g) (originalNativeDeck S i g x) = actualAlternatingDeck S 2 i (-g) :=
      actualAlternatingDeck_eq S 2 Ra i (-g) _
        ((originalNativeAtlas S).deck_mem i g x hx)
    rw [nativeGenuineTensorAverageZero, if_pos hxA, nativeGenuineTensorAverage]
    change _ = alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) i w
      (nativeSelfDualProjectionCLM (originalNativeAtlas S) (OriginalNativeColour S) H i x
        (nativeTensorAverage (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) 2 Ra i (fun y => rho y • decodedTensor S i f y) x))
    simp only [genuineDeckBlock, if_pos hx, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply]
    change _ = alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) i w
      (nativeSelfDualProjectionCLM (originalNativeAtlas S) (OriginalNativeColour S) H i x
        ((originalNativeOrder S i : ℝ)⁻¹ •
          ∑ g : ZMod (originalNativeOrder S i),
            Ra.deck i (-g) (originalNativeDeck S i g x)
              (rho (originalNativeDeck S i g x) •
                ∑ k : Fin 2 → Fin 4,
                  nativeCoefficientSlotDecoder (originalNativeAtlas S) (OriginalNativeColour S)
                    (originalNativeAdjoint S) 2 i k (f k (originalNativeDeck S i g x)))))
    simp only [hd]
    exact finite_matrix_sum_readback (originalNativeOrder S i : ℝ)⁻¹
      (fun g => rho (originalNativeDeck S i g x))
      (alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i w)
      (nativeSelfDualProjectionCLM (originalNativeAtlas S) (OriginalNativeColour S) H i x)
      (fun g => actualAlternatingDeck S 2 i (-g))
      (fun k => nativeCoefficientSlotDecoder (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) 2 i k)
      (fun g k => f k (originalNativeDeck S i g x))
  · have hxA : x ∉ (originalNativeAtlas S).domain i := hx
    simp only [genuineDeckBlock, if_neg hx, if_neg hxA, ContinuousLinearMap.zero_apply,
      Finset.sum_const_zero, nativeGenuineTensorAverageZero]
    let read : NativeAlternating 4 2 ASDAdjoint.AdjointModel →L[ℝ] NativeE 3 :=
      alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i w
    change 0 = read 0
    exact read.map_zero.symm

theorem genuineDiagonal_matrix_readback
    (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (C : Set (NativeE 4)) (hC : IsCompact C)
    (hCU : C ⊆ (originalNativeAtlas S).domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage Ra.toNativeLinearTransport i C)
    (w : Fin 2 → NativeE 4) (rho : NativeE 4 → ℝ) (j : ℕ) (x : NativeE 4) :
    (∑ g : ZMod (originalNativeOrder S i), ∑ k : Fin 2 → Fin 4,
      genuineDeckBlock S H i g k w rho x
        (schwartzReadout 4 3 m
          (nativeCoefficientDiagonal Ro i
            (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (k l)) 1 C hC hCU m
            (orderedStage (originalNativeAtlas S) (OriginalNativeColour S)
              (originalNativeAdjoint S) Ra Ro i C a) j)
          (originalNativeDeck S i g x))) =
      alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i w
        (genuineDiagonal (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) H Ra Ro i C hC hCU m a rho j x) :=
  genuineDeckMatrix_readback S H Ra i w rho _ x

theorem scalarDeckMatrix_readback (rho : NativeE 4 → ℝ)
    (f : NativeE 4 → NativeE 3) (x : NativeE 4) :
    (∑ g : ZMod (originalNativeOrder S i),
      scalarDeckBlock S i g rho x (f (originalNativeDeck S i g x))) =
      (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i)
        (if x ∈ originalNativeDomain S i then
          nativeColourAverage (originalNativeAtlas S) (OriginalNativeColour S)
            (originalNativeAdjoint S) i
            (fun y => rho y •
              (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
                (originalNativeAdjoint S) i).symm (f y)) x else 0) := by
  classical
  letI : NeZero (originalNativeOrder S i) :=
    ⟨Nat.ne_of_gt ((originalNativeAtlas S).order_pos i)⟩
  by_cases hx : x ∈ originalNativeDomain S i
  · simp only [scalarDeckBlock, if_pos hx, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, nativeColourAverage, map_smul, map_sum,
      Finset.smul_sum, smul_smul]
    rfl
  · simp only [scalarDeckBlock, if_neg hx, ContinuousLinearMap.zero_apply,
      Finset.sum_const_zero, map_zero]

theorem scalarDiagonal_matrix_readback
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 0)
    (C : Set (NativeE 4)) (hC : IsCompact C)
    (hCU : C ⊆ (originalNativeAtlas S).domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i C)
    (rho : NativeE 4 → ℝ) (j : ℕ) (x : NativeE 4) (w : Fin 0 → NativeE 4) :
    (∑ g : ZMod (originalNativeOrder S i),
      scalarDeckBlock S i g rho x
        (schwartzReadout 4 3 m
          (nativeCoefficientDiagonal R0 i (fun t => Fin.elim0 t) 1 C hC hCU m a j)
          (originalNativeDeck S i g x))) =
      (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i)
        (scalarDiagonal (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) R0 i C hC hCU m a rho j x w) :=
  scalarDeckMatrix_readback S i rho _ x

#print axioms genuineDeckMatrix_readback
#print axioms genuineDiagonal_matrix_readback
#print axioms scalarDiagonal_matrix_readback
end KnotHolonomy.P036OriginalDeckMatrixReadback

