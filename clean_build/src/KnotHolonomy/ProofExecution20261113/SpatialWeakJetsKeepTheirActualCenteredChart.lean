import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialWeakJetsKeepTheirActualCenteredChart

def ExpectedWholeB2420 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O : Set E), IsOpen O → ∀ a : E,
    let P := fun x : E => a + x
    let Oa := P ⁻¹' O
    let ν := μ.restrict O
    let νa := μ.restrict Oa
    MeasurePreserving P νa ν ∧ IsOpen Oa ∧
    (IsCompact (closure O) → IsCompact (closure Oa)) ∧
    ∀ u : Lp E 2 ν,
      ∃ ua : Lp E 2 νa,
        (⇑ua =ᵐ[νa] fun x => u (P x)) ∧ ‖ua‖ = ‖u‖ ∧
        ((∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            (∀ i j : Fin 3,
              (∫ x, (u x j * D i φ x - u x i * D j φ x) ∂ν) = 0) ∧
            (∫ x, ∑ i : Fin 3, u x i * D i φ x ∂ν) = 0) →
          ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Oa →
            (∀ i j : Fin 3,
              (∫ x, (ua x j * D i φ x - ua x i * D j φ x) ∂νa) = 0) ∧
            (∫ x, ∑ i : Fin 3, ua x i * D i φ x ∂νa) = 0) ∧
        ∀ d : Lp V 2 ν,
          ∃ da : Lp V 2 νa,
            (⇑da =ᵐ[νa] fun x => d (P x)) ∧ ‖da‖ = ‖d‖ ∧
            ((∀ᵐ x ∂ν, ∀ i j : Fin 3, d x (i,j) = d x (j,i)) →
              ∀ᵐ x ∂νa, ∀ i j : Fin 3, da x (i,j) = da x (j,i)) ∧
            ((∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
                ∀ i j : Fin 3,
                  (∫ x, u x j * D i φ x ∂ν) = -(∫ x, d x (i,j) * φ x ∂ν)) →
              ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Oa →
                ∀ i j : Fin 3,
                  (∫ x, ua x j * D i φ x ∂νa) = -(∫ x, da x (i,j) * φ x ∂νa))


open Filter Function

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev J3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev partialRead (i : Fin 3) (f : E3 → ℝ) (x : E3) := fderiv ℝ f x (basis3 i)

private theorem translated_restrict_preserving (a : E3) (O : Set E3) (hO : MeasurableSet O) :
    MeasurePreserving (fun x => a + x)
      ((volume : Measure E3).restrict ((fun x => a + x) ⁻¹' O)) (volume.restrict O) := by
  let P : E3 → E3 := fun x => a + x
  let μ := (volume : Measure E3)
  have hP : MeasurePreserving P μ μ := measurePreserving_add_left μ a
  refine ⟨hP.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hP.measurable hs, Measure.restrict_apply (hP.measurable hs),
    Measure.restrict_apply hs, ← Set.preimage_inter]
  rw [← Measure.map_apply hP.measurable (hs.inter hO), hP.map_eq]

private theorem compact_closure_translated_preimage (a : E3) {O : Set E3}
    (hO : IsCompact (closure O)) :
    IsCompact (closure ((fun x => a + x) ⁻¹' O)) := by
  let P := Homeomorph.addLeft a
  change IsCompact (closure (P ⁻¹' O))
  rw [← P.preimage_closure O]
  exact P.isCompact_preimage.mpr hO

private def shiftTest (a : E3) (φ : E3 → ℝ) (y : E3) : ℝ := φ (y - a)

private theorem shiftTest_apply (a : E3) (φ : E3 → ℝ) (x : E3) :
    shiftTest a φ (a + x) = φ x := by
  change φ (a + x - a) = φ x
  rw [add_sub_cancel_left]

private theorem shiftTest_part (a : E3) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) (x : E3) :
    partialRead i (shiftTest a φ) (a + x) = partialRead i φ x := by
  let back : E3 → E3 := fun y => y - a
  have hb : HasFDerivAt back (ContinuousLinearMap.id ℝ E3) (a + x) :=
    (hasFDerivAt_id (a + x)).sub_const a
  have hφAt : DifferentiableAt ℝ φ (back (a + x)) :=
    hφ.differentiable (by simp) (back (a + x))
  have hD := DFunLike.congr_fun (hφAt.hasFDerivAt.comp (a + x) hb).fderiv (basis3 i)
  change fderiv ℝ (shiftTest a φ) (a + x) (basis3 i) =
    (fderiv ℝ φ (a + x - a)).comp (ContinuousLinearMap.id ℝ E3) (basis3 i) at hD
  simpa only [add_sub_cancel_left, ContinuousLinearMap.comp_id] using hD

private theorem shiftTest_admissible (a : E3) {O : Set E3} {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ (fun x => a + x) ⁻¹' O) :
    ContDiff ℝ ∞ (shiftTest a φ) ∧ HasCompactSupport (shiftTest a φ) ∧
      tsupport (shiftTest a φ) ⊆ O := by
  let back := Homeomorph.subRight a
  have hB : ContDiff ℝ ∞ (fun y : E3 => y - a) := contDiff_id.sub contDiff_const
  have hSmooth : ContDiff ℝ ∞ (shiftTest a φ) := hφ.comp hB
  have hCompact : HasCompactSupport (shiftTest a φ) := hφc.comp_homeomorph back
  refine ⟨hSmooth, hCompact, ?_⟩
  have hPre : tsupport (shiftTest a φ) ⊆ (fun y => y - a) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ back.continuous
  intro y hy
  have h := hφO (hPre hy)
  change a + (y - a) ∈ O at h
  rwa [add_comm a, sub_add_cancel] at h

private theorem integrate_comp_representative {Z : Type*} {ν νa : Measure E3}
    {P : E3 → E3} (hP : MeasurePreserving P νa ν) (hEmb : MeasurableEmbedding P)
    {f fa : E3 → Z} (hAE : fa =ᵐ[νa] fun x => f (P x))
    (I J : E3 → Z → ℝ) (hI : ∀ x w, I x w = J (P x) w) :
    (∫ x, I x (fa x) ∂νa) = ∫ y, J y (f y) ∂ν := by
  calc
    _ = ∫ x, J (P x) (f (P x)) ∂νa :=
      integral_congr_ae (hAE.mono fun x hx => (congrArg (I x) hx).trans (hI x (f (P x))))
    _ = _ := hP.integral_comp hEmb (fun y => J y (f y))

/-- Exact affine centering preserves the original restricted spatial weak rows. -/
theorem the_spatial_weak_jets_keep_their_actual_centered_chart :
    ExpectedWholeB2420 := by
  intro O hO a P Oa ν νa
  let e := Homeomorph.addLeft a
  have hP : MeasurePreserving P νa ν := translated_restrict_preserving a O hO.measurableSet
  have hEmb : MeasurableEmbedding P := e.toMeasurableEquiv.measurableEmbedding
  have hOpen : IsOpen Oa := hO.preimage e.continuous
  refine ⟨hP, hOpen, compact_closure_translated_preimage a, ?_⟩
  intro u
  let ua := Lp.compMeasurePreserving P hP u
  have hu : (⇑ua) =ᵐ[νa] fun x => u (P x) := Lp.coeFn_compMeasurePreserving u hP
  refine ⟨ua, hu, Lp.norm_compMeasurePreserving u hP, ?_, ?_⟩
  · intro hWeak φ hφ hφc hφO
    let ψ := shiftTest a φ
    obtain ⟨hψ, hψc, hψO⟩ := shiftTest_admissible a hφ hφc hφO
    have hShift (i : Fin 3) (x : E3) : partialRead i ψ (P x) = partialRead i φ x :=
      shiftTest_part a hφ i x
    obtain ⟨hCurl, hDiv⟩ := hWeak ψ hψ hψc hψO
    constructor
    · intro i j
      exact (integrate_comp_representative hP hEmb hu
        (fun x w => w j * partialRead i φ x - w i * partialRead j φ x)
        (fun y w => w j * partialRead i ψ y - w i * partialRead j ψ y)
        (fun x _ => by rw [hShift i x, hShift j x])).trans (hCurl i j)
    · exact (integrate_comp_representative hP hEmb hu
        (fun x w => ∑ i : Fin 3, w i * partialRead i φ x)
        (fun y w => ∑ i : Fin 3, w i * partialRead i ψ y)
        (fun x _ => Finset.sum_congr rfl fun i _ => by rw [hShift i x])).trans hDiv
  · intro d
    let da := Lp.compMeasurePreserving P hP d
    have hd : (⇑da) =ᵐ[νa] fun x => d (P x) := Lp.coeFn_compMeasurePreserving d hP
    refine ⟨da, hd, Lp.norm_compMeasurePreserving d hP, ?_, ?_⟩
    · intro hs
      have hPull : ∀ᵐ x ∂νa, ∀ i j : Fin 3, d (P x) (i,j) = d (P x) (j,i) :=
        hP.quasiMeasurePreserving.ae hs
      filter_upwards [hd, hPull] with x hx hsx
      intro i j
      rw [hx, hsx i j]
    · intro hWeak φ hφ hφc hφO i j
      let ψ := shiftTest a φ
      obtain ⟨hψ, hψc, hψO⟩ := shiftTest_admissible a hφ hφc hφO
      have hShift (x : E3) : partialRead i ψ (P x) = partialRead i φ x :=
        shiftTest_part a hφ i x
      have hValue (x : E3) : ψ (P x) = φ x := shiftTest_apply a φ x
      have hLeft := integrate_comp_representative hP hEmb hu
        (fun x w => w j * partialRead i φ x)
        (fun y w => w j * partialRead i ψ y) (fun x _ => by rw [hShift x])
      have hRight := integrate_comp_representative hP hEmb hd
        (fun x (w : J3) => w (i,j) * φ x)
        (fun y (w : J3) => w (i,j) * ψ y) (fun x _ => by rw [hValue x])
      exact hLeft.trans ((hWeak ψ hψ hψc hψO i j).trans (congrArg Neg.neg hRight.symm))

end KnotHolonomy.ProofExecution20261113.SpatialWeakJetsKeepTheirActualCenteredChart
