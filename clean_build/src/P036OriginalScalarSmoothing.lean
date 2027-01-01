import P036OriginalSmoothingProjection

/-! The actual scalar part of the E03/E07 smoothing chain. The adopted
rank-zero coefficient diagonal is decoded in the same original colour
frame and averaged by the original finite deck action. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalScalarSmoothing
open NativeCompactMultipliers NativeInvariantSmoothing
open P036OriginalCoefficientSmoothing P036OriginalSmoothingProjection
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)

/-- The canonical rank-zero tensor with the specified original fibre value. -/
def rankZeroOfColour (i : A.Chart) : V i →L[ℝ] NativeOrdered A.dimension 0 (V i) :=
  (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).comp
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ A.Model (V i) (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem rankZeroOfColour_apply (i : A.Chart) (a : V i) (w : Fin 0 → A.Model) :
    rankZeroOfColour A V i a w = a := rfl

/-- Literal E03 coefficient diagonal, decoded by the original colour frame. -/
def scalarDiagonalUnaveraged (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i K)
    (j : ℕ) (x : A.Model) : V i :=
  (Geometry.GG37.nativeColour A V B i).symm
    (schwartzReadout A.dimension 3 m
      (nativeCoefficientDiagonal R0 i (fun t => Fin.elim0 t) 1 K hK hKU m a j) x)

theorem scalarDiagonalUnaveraged_smooth (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i K)
    (j : ℕ) :
    ContDiff ℝ ∞ (scalarDiagonalUnaveraged A V B R0 i K hK hKU m a j) :=
  (Geometry.GG37.nativeColour A V B i).symm.toContinuousLinearEquiv.contDiff.comp
    ((schwartzReadout A.dimension 3 m
      (nativeCoefficientDiagonal R0 i (fun t => Fin.elim0 t) 1 K hK hKU m a j)).smooth ⊤)

/-- E07's actual scalar deck average, extended by zero outside the full chart. -/
def scalarDiagonalColour (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) (x : A.Model) : V i := by
  classical
  exact if x ∈ A.domain i then nativeColourAverage A V B i
    (fun y => rho y • scalarDiagonalUnaveraged A V B R0 i K hK hKU m a j y) x else 0

/-- The actual scalar approximant in the original ordered rank-zero fibre. -/
def scalarDiagonal (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) (x : A.Model) : NativeOrdered A.dimension 0 (V i) :=
  rankZeroOfColour A V i (scalarDiagonalColour A V B R0 i K hK hKU m a rho j x)

theorem scalarDiagonal_smooth (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (hrho : ContDiff ℝ ∞ rho) (j : ℕ) :
    ContDiffOn ℝ ∞ (scalarDiagonal A V B R0 i K hK hKU m a rho j) (A.domain i) := by
  apply (rankZeroOfColour A V i).contDiff.comp_contDiffOn
  have h := nativeColourAverage_smooth A V B i
    (fun y => rho y • scalarDiagonalUnaveraged A V B R0 i K hK hKU m a j y)
    (hrho.smul (scalarDiagonalUnaveraged_smooth A V B R0 i K hK hKU m a j)).contDiffOn
  exact h.congr (fun x hx => by simp only [scalarDiagonalColour, if_pos hx])

theorem scalarDiagonal_deck (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) (g : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    scalarDiagonal A V B R0 i K hK hKU m a rho j (A.deck i g x) =
      R0.deck i g x (scalarDiagonal A V B R0 i K hK hKU m a rho j x) := by
  apply ContinuousMultilinearMap.ext
  intro w
  rw [R0.deck_apply i g x hx]
  simp only [scalarDiagonal, rankZeroOfColour_apply, scalarDiagonalColour,
    if_pos hx, if_pos (A.deck_mem i g x hx)]
  exact nativeColourAverage_deck A V B i _ g x hx

theorem scalarDiagonal_outside (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) (x : A.Model) (hx : x ∉ A.domain i) :
    scalarDiagonal A V B R0 i K hK hKU m a rho j x = 0 := by
  simp only [scalarDiagonal, scalarDiagonalColour, if_neg hx, map_zero]

theorem scalarDiagonal_support_image (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (j : ℕ) (x : A.Model) (hx : x ∈ A.domain i)
    (hp : A.projection i x ∉ A.projection i '' tsupport rho) :
    scalarDiagonal A V B R0 i K hK hKU m a rho j x = 0 := by
  have havg := nativeColourAverage_support A V B i
    (fun y => rho y • scalarDiagonalUnaveraged A V B R0 i K hK hKU m a j y)
    (A.projection i '' tsupport rho) (by
      intro y hy hp
      have hz : rho y = 0 := by
        by_contra h
        exact hp ⟨y, subset_closure h, rfl⟩
      rw [hz]
      exact _root_.zero_smul ℝ _) x hx hp
  simp only [scalarDiagonal, scalarDiagonalColour, if_pos hx, havg, map_zero]

/-- The same fixed compact deck orbit supports every scalar approximant. -/
theorem scalarDiagonal_tsupport (R0 : NativeOrderedTensorData A V B 0)
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (m : ℕ) (a : NativeCompactTestStages.nativeChartStage R0.toNativeLinearTransport i K)
    (rho : A.Model → ℝ) (hrhoK : HasCompactSupport rho)
    (hrhoU : tsupport rho ⊆ A.domain i) (j : ℕ) :
    tsupport (scalarDiagonal A V B R0 i K hK hKU m a rho j) ⊆
      deckOrbitSupport A i (tsupport rho) := by
  apply closure_minimal _ (deckOrbitSupport_compact A i (tsupport rho) hrhoK hrhoU).isClosed
  intro x hx
  have hxu : x ∈ A.domain i := by
    by_contra h
    exact hx (scalarDiagonal_outside A V B R0 i K hK hKU m a rho j x h)
  have hpx : A.projection i x ∈ A.projection i '' tsupport rho := by
    by_contra h
    exact hx (scalarDiagonal_support_image A V B R0 i K hK hKU m a rho j x hxu h)
  obtain ⟨y,hy,hpy⟩ := hpx
  obtain ⟨g,hg⟩ := (A.projection_fibres i y x (hrhoU hy) hxu).mp hpy
  exact Set.mem_iUnion.mpr ⟨g,y,hy,hg⟩

#print axioms scalarDiagonal_smooth
#print axioms scalarDiagonal_deck
#print axioms scalarDiagonal_tsupport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalScalarSmoothing

