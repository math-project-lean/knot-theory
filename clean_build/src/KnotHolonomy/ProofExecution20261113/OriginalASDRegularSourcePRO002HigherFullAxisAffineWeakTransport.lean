import KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineWeakTransport
abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev Word := List (Fin 4)

/-- The fixed affine parent transports the entire existing finite weak jet
into coordinates centered at the actual axis point. Its explicit zero-word
identity is retained for the later original native return. No assertion that
the actual center is zero is used. -/
theorem same_actual_translation_supplies_all_centered_weak_jets
    (r : ℕ) (center : V) (U : Set V) (hU : IsOpen U) :
    let A := EuclideanSpace ℝ (Fin r)
    let flat := (volume : Measure V).restrict U
    let Uhat := (fun z : V => center+z) ⁻¹' U
    let flatHat := (volume : Measure V).restrict Uhat
    ∃ pull : Lp A 2 flat ≃L[ℝ] Lp A 2 flatHat,
      (∀ f : Lp A 2 flat,
        (fun z => pull f z) =ᵐ[flatHat] fun z => f (center+z)) ∧
      ∀ (k : ℕ) (jets : Word → Lp A 2 flat), OrderedWeakJets U k jets →
        ∃ out : Word → Lp A 2 flatHat,
          OrderedWeakJets Uhat k out ∧ out [] = pull (jets []) := by
  intro A flat Uhat flatHat
  let L : V ≃L[ℝ] V := ContinuousLinearEquiv.refl ℝ V
  have hDet : LinearMap.det L.toLinearEquiv.toLinearMap = 1 := by
    change LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) = 1
    exact LinearMap.det_id
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| := by
    rw [hDet,abs_one]
    exact zero_lt_one
  have hMap : Measure.map (fun z : V => center+L z) (volume : Measure V) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) •
        (volume : Measure V) := by
    rw [hDet,abs_one,inv_one,ENNReal.ofReal_one,one_smul]
    change Measure.map (fun z : V => center+z) (volume : Measure V) = volume
    exact (measurePreserving_add_left (volume : Measure V) center).map_eq
  obtain ⟨pull,hPull,hBack,hZero,hBackZero,hInv,hBackInv,hAll⟩ :=
    OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets.the_same_affine_pullback_transports_the_whole_finite_ordered_weak_jet_in_both_directions
      r center L hJac hMap U hU
  refine ⟨pull,hPull,?_⟩
  intro k jets hWeak
  obtain ⟨D,hD,hForward,hBackward,hBound,hBackBound⟩ := hAll k
  let out : Word → Lp A 2 flatHat := fun word =>
    ∑ a : Fin word.length → Fin 4,
      (∏ j : Fin word.length,
        (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
          pull (jets (List.ofFn a))
  refine ⟨out,?_,?_⟩
  · intro word i hi v hv hc hs
    exact ((hForward jets).mp
      (fun word i hi v hv => hWeak word i hi v hv.1 hv.2.1 hv.2.2))
        word i hi v ⟨hv,hc,hs⟩
  · exact hZero jets

/-- The same actual linear deck action preserves the exact restricted flat
measure on every centered ball. The source and target restrictions agree by
its norm identity, without replacing their measure. -/
theorem same_linear_deck_action_preserves_the_centered_ball_measure
    (D : V ≃ₗᵢ[ℝ] V) (radius : ℝ) :
    MeasurePreserving D
      ((volume : Measure V).restrict (Metric.ball 0 radius))
      ((volume : Measure V).restrict (Metric.ball 0 radius)) := by
  have hPre : D ⁻¹' Metric.ball (0 : V) radius = Metric.ball (0 : V) radius := by
    ext z
    simp only [mem_preimage,Metric.mem_ball,dist_zero_right,D.norm_map]
  have hGlobal : MeasurePreserving (D : V → V)
      (volume : Measure V) (volume : Measure V) :=
    LinearIsometryEquiv.measurePreserving D
  have hB : MeasurableSet (Metric.ball (0 : V) radius) := Metric.isOpen_ball.measurableSet
  have hRestr : MeasurePreserving (D : V → V)
      ((volume : Measure V).restrict (D ⁻¹' Metric.ball (0 : V) radius))
      ((volume : Measure V).restrict (Metric.ball (0 : V) radius)) :=
    hGlobal.restrict_preimage hB
  rw [hPre] at hRestr
  exact hRestr

/-- A centered literal read inherits the very same completed deck law. The
translation and deck measure maps are supplied independently of any native
return, and the action fixes the given actual center. -/
theorem same_centered_literal_zero_retains_the_given_completed_deck_law
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (center : V) (U : Set V) (hU : MeasurableSet U)
    (D : V ≃ₗᵢ[ℝ] V) (R : F ≃ₗᵢ[ℝ] F) (hFix : D center = center) :
    let flat := (volume : Measure V).restrict U
    let Uhat := (fun z : V => center+z) ⁻¹' U
    let flatHat := (volume : Measure V).restrict Uhat
    MeasurePreserving D.symm flatHat flatHat →
    ∀ (f : Lp F 2 flat) (fhat : Lp F 2 flatHat),
      ((fun z => fhat z) =ᵐ[flatHat] fun z => f (center+z)) →
      ((fun z => R (f (D.symm z))) =ᵐ[flat] fun z => f z) →
      ((fun z => R (fhat (D.symm z))) =ᵐ[flatHat] fun z => fhat z) := by
  intro flat Uhat flatHat hDeckMP f fhat hRead hEquiv
  have hTranslate : MeasurePreserving (fun z : V => center+z) flatHat flat :=
    (measurePreserving_add_left (volume : Measure V) center).restrict_preimage hU
  have hInvFix : D.symm center = center := by
    apply D.injective
    rw [D.apply_symm_apply,hFix]
  have hMove (z : V) : D.symm (center+z) = center+D.symm z := by
    rw [map_add,hInvFix]
  filter_upwards [hRead,hDeckMP.quasiMeasurePreserving.ae hRead,
    hTranslate.quasiMeasurePreserving.ae hEquiv] with z hz hd he
  rw [hz,hd]
  rw [hMove] at he
  exact he

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineWeakTransport
