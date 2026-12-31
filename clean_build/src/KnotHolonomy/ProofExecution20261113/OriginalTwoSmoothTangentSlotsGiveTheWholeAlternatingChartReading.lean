import KnotHolonomy.ProofExecution20261113.OriginalPhysicalTimeWedgesLiftSmoothlyAcrossTheEntireAxis

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 10000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open LeviCivitaSmooth
open private smooth_components from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalTimeWedgesLiftSmoothlyAcrossTheEntireAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoSmoothTangentSlotsGiveTheWholeAlternatingChartReading

section

variable {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P]

/-- Both entries in each frame evaluation come from smooth vector fields
on the source of the same native chart. -/
private theorem smooth_frame_coefficients
    (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ q : P, ∀ V W : ∀ x : P, TangentSpace (𝓡 4) x,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q →
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 4) P)) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => γ x ![V x, W x]) q)
    (p : P) (i : Fin 2 → Fin 4) :
    ContDiffOn ℝ ∞ (fun w =>
      γ ((extChartAt (𝓡 4) p).symm w) (fun j => chartFrame p w (i j)))
      (extChartAt (𝓡 4) p).target := by
  let c := extChartAt (𝓡 4) p
  let Y := fun j : Fin 2 =>
    nativeChartCoordinateField (𝓡 4) p (EuclideanSpace.basisFun (Fin 4) ℝ (i j))
  intro z hz
  have hx : c.symm z ∈ c.source := c.map_target hz
  have hs := h (c.symm z) (Y 0) (Y 1)
    (coordinateField_smoothAt p _ hx) (coordinateField_smoothAt p _ hx)
  have ho : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 4) p
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p z hz).contMDiffAt
    (ho.mem_nhds hz)
  have hd := (hs.comp z hc).contDiffAt
  apply (hd.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ho.mem_nhds hz] with w hw
  change γ (c.symm w) (fun j => chartFrame p w (i j)) =
    γ (c.symm w) ![Y 0 (c.symm w), Y 1 (c.symm w)]
  have he : (fun j => Y j (c.symm w)) = (fun j => chartFrame p w (i j)) := by
    funext j
    exact nativeChartCoordinateField_inverseChart (𝓡 4) p _ hw
  rw [← he]
  apply congrArg (γ (c.symm w))
  funext j
  fin_cases j <;> rfl

end

/-- Reconstruct the alternating map from its ordered basis evaluations.
The restricted derivative here agrees with the full derivative at every
point of the open target. -/
theorem two_smooth_tangent_slots_give_the_whole_alternating_chart_reading :
    ∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
      [IsManifold (𝓡 4) ∞ P]
      (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      (∀ q, ∀ V W : VF, smooth V q → smooth W q →
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => γ x ![V x, W x]) q) →
      let c := fun p : P => extChartAt (𝓡 4) p
      let E : ∀ (p : P) (z : Model 4), Model 4 →L[ℝ] TangentSpace (𝓡 4) ((c p).symm z) :=
        fun p z => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target z
      CovariantSobolev.SmoothTensor ℝ (fun q => (γ q).toContinuousMultilinearMap) ∧
        ∀ p : P, ContDiffOn ℝ ∞ (fun w =>
          (γ ((c p).symm w)).compContinuousLinearMap (E p w)) (c p).target := by
  intro P _ _ _ γ VF smooth h c E
  have hf := smooth_frame_coefficients γ h
  constructor
  · intro p i
    exact (hf p i).mono (fun _ hz => hz.1)
  · intro p
    apply smooth_components
    intro i
    apply (hf p i).congr
    intro w hw
    dsimp only [E]
    rewrite [mfderivWithin_of_mem_nhds
      ((isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds hw)]
    rfl

private theorem checkedExpected :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
      [IsManifold (𝓡 4) ∞ P]
      (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      let VF := ∀ q : P, TangentSpace (𝓡 4) q
      let smooth := fun (V : VF) (q : P) =>
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) P)) q
      (∀ q, ∀ V W : VF, smooth V q → smooth W q →
        ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => γ x ![V x, W x]) q) →
      let c := fun p : P => extChartAt (𝓡 4) p
      let E : ∀ (p : P) (z : Model 4), Model 4 →L[ℝ] TangentSpace (𝓡 4) ((c p).symm z) :=
        fun p z => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target z
      CovariantSobolev.SmoothTensor ℝ (fun q => (γ q).toContinuousMultilinearMap) ∧
        ∀ p : P, ContDiffOn ℝ ∞ (fun w =>
          (γ ((c p).symm w)).compContinuousLinearMap (E p w)) (c p).target := two_smooth_tangent_slots_give_the_whole_alternating_chart_reading

end KnotHolonomy.ProofExecution20261113.OriginalTwoSmoothTangentSlotsGiveTheWholeAlternatingChartReading
