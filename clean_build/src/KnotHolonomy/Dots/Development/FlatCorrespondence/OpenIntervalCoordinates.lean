import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Actual inverse inclusion and native time tangents on an open real domain.
The totalized map is used only on the original open set. All derivative
identifications follow by differentiating actual inverse identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold NormedSpace Bundle
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (S : TopologicalSpace.Opens ℝ) (a : S)

/-- The real coordinate inverse on the actual open parameter domain. -/
def openIntervalLift (t : ℝ) : S := by
  classical
  exact if ht : t ∈ S then ⟨t, ht⟩ else a

@[simp] theorem openIntervalLift_coe {t : ℝ} (ht : t ∈ S) :
    (openIntervalLift S a t : ℝ) = t := by simp [openIntervalLift, ht]

@[simp] theorem openIntervalLift_val (t : S) : openIntervalLift S a t = t := by
  apply Subtype.ext
  exact openIntervalLift_coe S a t.property

/-- True native smoothness on the open domain, without an outside extension claim. -/
theorem openIntervalLift_contMDiffAt {t : ℝ} (ht : t ∈ S) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (openIntervalLift S a) t := by
  apply (ContMDiffAt.subtypeVal_comp_iff S _ _).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [S.isOpen.mem_nhds ht] with r hr
  exact openIntervalLift_coe S a hr

theorem openIntervalLift_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (openIntervalLift S a) S :=
  fun _ ht => (openIntervalLift_contMDiffAt S a ht).contMDiffWithinAt

/-- The actual coordinate unit tangent, transported through the genuine
derivative of the inverse inclusion. -/
def openIntervalUnitTangent (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (openIntervalLift S a t) :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (openIntervalLift S a) t
    ((fromTangentSpace (𝕜 := ℝ) t).symm 1)

/-- The bundled actual time tangent is genuinely smooth on the true interval. -/
theorem openIntervalUnitTangent_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t => (⟨openIntervalLift S a t, openIntervalUnitTangent S a t⟩ :
        TangentBundle 𝓘(ℝ, ℝ) S)) S := by
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => (⟨t, (fromTangentSpace (𝕜 := ℝ) t).symm 1⟩ :
        TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hd := (openIntervalLift_contMDiffOn S a).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) S.isOpen.uniqueMDiffOn
  have hc := hd.comp hu.contMDiffOn (fun t ht => ht)
  apply hc.congr
  intro t ht
  dsimp [Function.comp_def, tangentMapWithin, openIntervalUnitTangent]
  rw [mfderivWithin_of_mem_nhds (S.isOpen.mem_nhds ht)]

/-- The actual inclusion maps the constructed tangent to the ambient unit
vector, with the canonical vector-space tangent conversion shown explicitly. -/
theorem openIntervalUnitTangent_inclusion {t : ℝ} (ht : t ∈ S) :
    fromTangentSpace (𝕜 := ℝ) (openIntervalLift S a t : ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : S → ℝ) (openIntervalLift S a t)
        (openIntervalUnitTangent S a t)) = 1 := by
  have hg : (Subtype.val : S → ℝ) ∘ openIntervalLift S a =ᶠ[𝓝 t] id := by
    filter_upwards [S.isOpen.mem_nhds ht] with r hr
    exact openIntervalLift_coe S a hr
  have hc := mfderiv_comp t
    ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞)).mdifferentiableAt (by simp))
    ((openIntervalLift_contMDiffAt S a ht).mdifferentiableAt (by simp))
  have he := hg.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
  rw [he, mfderiv_id] at hc
  have hv := congrArg (fun L => L ((fromTangentSpace (𝕜 := ℝ) t).symm 1)) hc
  convert! hv.symm using 1

end KnotHolonomy.Dots.Development.FlatCorrespondence
