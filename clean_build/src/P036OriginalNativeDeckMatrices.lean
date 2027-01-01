import P036OriginalSmoothingProjection
import P036OriginalNativeDeckGraph

/-! Concrete compact matrices for the ACTUAL original finite deck average
and genuine Hodge projector. Every matrix is generated from the original
deck actions and the same scalar cutoff; no arbitrary multiplier is an
input to the final smoothing convergence. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.P036OriginalNativeDeckMatrices
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeInvariantSmoothing
open P036OriginalCoefficientSmoothing P036OriginalSmoothingProjection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The literal original alternating deck transport is constant in the
base point, as both its colour and tangent maps are the original fixed
linear maps. -/
def actualAlternatingDeck (q : ℕ) (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) :
    NativeAlternating 4 q ASDAdjoint.AdjointModel →L[ℝ]
      NativeAlternating 4 q ASDAdjoint.AdjointModel :=
  ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (NativeE 4)
    ASDAdjoint.AdjointModel ASDAdjoint.AdjointModel (Fin q))
      (originalNativeColourDeck S i g).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (originalNativeDeck S i g).symm.toContinuousLinearMap)

theorem actualAlternatingDeck_eq (q : ℕ)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (i : OriginalNativeChart S) (g : ZMod (originalNativeOrder S i))
    (x : NativeE 4) (hx : x ∈ originalNativeDomain S i) :
    Ra.deck i g x = actualAlternatingDeck S q i g := by
  apply ContinuousLinearMap.ext
  intro T
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Ra.deck_apply i g x hx]
  rfl

variable [T2Space (Completion.Ambient d)]
variable (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S))
variable (i : OriginalNativeChart S)

/-- One compact matrix summand of the exact genuine deck-average chain. -/
def genuineDeckBlock (g : ZMod (originalNativeOrder S i))
    (k : Fin 2 → Fin 4) (w : Fin 2 → NativeE 4)
    (rho : NativeE 4 → ℝ) (x : NativeE 4) : NativeE 3 →L[ℝ] NativeE 3 := by
  classical
  exact if x ∈ originalNativeDomain S i then
    (((originalNativeOrder S i : ℝ)⁻¹) * rho (originalNativeDeck S i g x)) •
      ((alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i w).comp
        ((nativeSelfDualProjectionCLM (originalNativeAtlas S) (OriginalNativeColour S) H i x).comp
          ((actualAlternatingDeck S 2 i (-g)).comp
            (nativeCoefficientSlotDecoder (originalNativeAtlas S) (OriginalNativeColour S)
              (originalNativeAdjoint S) 2 i k))))
  else 0

/-- The finite deck orbit of the ORIGINAL cutoff support is common to all
generated matrices and all approximation indices. -/
theorem genuineDeckBlock_off
    (g : ZMod (originalNativeOrder S i)) (k : Fin 2 → Fin 4)
    (w : Fin 2 → NativeE 4) (rho : NativeE 4 → ℝ) (x : NativeE 4)
    (hx : x ∉ deckOrbitSupport (originalNativeAtlas S) i (tsupport rho)) :
    genuineDeckBlock S H i g k w rho x = 0 := by
  classical
  have hz : rho (originalNativeDeck S i g x) = 0 := by
    by_contra hn
    have hs : originalNativeDeck S i g x ∈ tsupport rho := subset_closure hn
    have hback : originalNativeDeck S i (-g) (originalNativeDeck S i g x) = x := by
      rw [← originalNativeDeck_add, neg_add_cancel, originalNativeDeck_zero]
    exact hx (Set.mem_iUnion.mpr ⟨-g,originalNativeDeck S i g x,hs,hback⟩)
  by_cases hu : x ∈ originalNativeDomain S i
  · rw [genuineDeckBlock, if_pos hu, hz, mul_zero]
    exact _root_.zero_smul ℝ
      ((alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i w).comp
        ((nativeSelfDualProjectionCLM (originalNativeAtlas S) (OriginalNativeColour S) H i x).comp
          ((actualAlternatingDeck S 2 i (-g)).comp
            (nativeCoefficientSlotDecoder (originalNativeAtlas S) (OriginalNativeColour S)
              (originalNativeAdjoint S) 2 i k))))
  · exact if_neg hu

theorem genuineDeckBlock_tsupport
    (g : ZMod (originalNativeOrder S i)) (k : Fin 2 → Fin 4)
    (w : Fin 2 → NativeE 4) (rho : NativeE 4 → ℝ)
    (hrhoK : HasCompactSupport rho)
    (hrhoU : tsupport rho ⊆ originalNativeDomain S i) :
    tsupport (genuineDeckBlock S H i g k w rho) ⊆
      deckOrbitSupport (originalNativeAtlas S) i (tsupport rho) := by
  apply closure_minimal _
    (deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU).isClosed
  intro x hx
  by_contra h
  exact hx (genuineDeckBlock_off S H i g k w rho x h)

theorem genuineDeckBlock_smooth
    (g : ZMod (originalNativeOrder S i)) (k : Fin 2 → Fin 4)
    (w : Fin 2 → NativeE 4) (rho : NativeE 4 → ℝ)
    (hrho : ContDiff ℝ ∞ rho) (hrhoK : HasCompactSupport rho)
    (hrhoU : tsupport rho ⊆ originalNativeDomain S i) :
    ContDiff ℝ ∞ (genuineDeckBlock S H i g k w rho) := by
  apply NativeCompactTestStages.contDiff_of_compact_inside
    ((originalNativeAtlas S).domain_open i)
    (deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU)
    (deckOrbitSupport_subset (originalNativeAtlas S) i (tsupport rho) hrhoU)
    (genuineDeckBlock S H i g k w rho)
  · have hs : ContDiffOn ℝ ∞
        (fun x => (originalNativeOrder S i : ℝ)⁻¹ * rho (originalNativeDeck S i g x))
        (originalNativeDomain S i) :=
      (contDiff_const.mul (hrho.comp (originalNativeDeck S i g).contDiff)).contDiffOn
    have hm : ContDiffOn ℝ ∞
        (fun x => (alternatingColourReadout (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) i w).comp
          ((nativeSelfDualProjectionCLM (originalNativeAtlas S) (OriginalNativeColour S) H i x).comp
            ((actualAlternatingDeck S 2 i (-g)).comp
              (nativeCoefficientSlotDecoder (originalNativeAtlas S) (OriginalNativeColour S)
                (originalNativeAdjoint S) 2 i k))))
        (originalNativeDomain S i) := contDiffOn_const.clm_comp
      ((nativeSelfDualProjectionCLM_smooth (originalNativeAtlas S) (OriginalNativeColour S) H i).clm_comp
        (contDiffOn_const.clm_comp contDiffOn_const))
    exact (hs.smul hm).congr (fun x hx => by simp [genuineDeckBlock, hx])
  · exact genuineDeckBlock_off S H i g k w rho

/-- Actual scalar deck averaging has the same kind of generated compact
matrix, with no added rank-zero alternating-data assumption. -/
def scalarDeckBlock (g : ZMod (originalNativeOrder S i))
    (rho : NativeE 4 → ℝ) (x : NativeE 4) : NativeE 3 →L[ℝ] NativeE 3 := by
  classical
  exact if x ∈ originalNativeDomain S i then
    (((originalNativeOrder S i : ℝ)⁻¹) * rho (originalNativeDeck S i g x)) •
      ((Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((originalNativeColourDeck S i (-g)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
            (originalNativeAdjoint S) i).symm.toContinuousLinearEquiv.toContinuousLinearMap))
  else 0

theorem scalarDeckBlock_off (g : ZMod (originalNativeOrder S i))
    (rho : NativeE 4 → ℝ) (x : NativeE 4)
    (hx : x ∉ deckOrbitSupport (originalNativeAtlas S) i (tsupport rho)) :
    scalarDeckBlock S i g rho x = 0 := by
  classical
  have hz : rho (originalNativeDeck S i g x) = 0 := by
    by_contra hn
    have hback : originalNativeDeck S i (-g) (originalNativeDeck S i g x) = x := by
      rw [← originalNativeDeck_add, neg_add_cancel, originalNativeDeck_zero]
    exact hx (Set.mem_iUnion.mpr ⟨-g,originalNativeDeck S i g x,subset_closure hn,hback⟩)
  by_cases hu : x ∈ originalNativeDomain S i
  · rw [scalarDeckBlock, if_pos hu, hz, mul_zero]
    simp only [_root_.zero_smul]
  · exact if_neg hu

theorem scalarDeckBlock_tsupport (g : ZMod (originalNativeOrder S i))
    (rho : NativeE 4 → ℝ) (hrhoK : HasCompactSupport rho)
    (hrhoU : tsupport rho ⊆ originalNativeDomain S i) :
    tsupport (scalarDeckBlock S i g rho) ⊆
      deckOrbitSupport (originalNativeAtlas S) i (tsupport rho) := by
  apply closure_minimal _
    (deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU).isClosed
  intro x hx
  by_contra h
  exact hx (scalarDeckBlock_off S i g rho x h)

theorem scalarDeckBlock_smooth (g : ZMod (originalNativeOrder S i))
    (rho : NativeE 4 → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ originalNativeDomain S i) :
    ContDiff ℝ ∞ (scalarDeckBlock S i g rho) := by
  apply NativeCompactTestStages.contDiff_of_compact_inside
    ((originalNativeAtlas S).domain_open i)
    (deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU)
    (deckOrbitSupport_subset (originalNativeAtlas S) i (tsupport rho) hrhoU)
    (scalarDeckBlock S i g rho)
  · have hs : ContDiffOn ℝ ∞
        (fun x => (originalNativeOrder S i : ℝ)⁻¹ * rho (originalNativeDeck S i g x))
        (originalNativeDomain S i) :=
      (contDiff_const.mul (hrho.comp (originalNativeDeck S i g).contDiff)).contDiffOn
    let M : NativeE 3 →L[ℝ] NativeE 3 :=
      (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) i).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((originalNativeColourDeck S i (-g)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
            (originalNativeAdjoint S) i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    have hm : ContDiffOn ℝ ∞ (fun _ : NativeE 4 => M) (originalNativeDomain S i) := contDiffOn_const
    exact (hs.smul hm).congr (fun x hx => by simp [scalarDeckBlock, hx, M])
  · exact scalarDeckBlock_off S i g rho

#print axioms actualAlternatingDeck_eq
#print axioms genuineDeckBlock_smooth
#print axioms scalarDeckBlock_smooth
end KnotHolonomy.P036OriginalNativeDeckMatrices

