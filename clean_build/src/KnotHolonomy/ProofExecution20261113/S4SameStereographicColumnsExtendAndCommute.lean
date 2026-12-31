import KnotHolonomy.ProofExecution20261113.S4NativeGlobalCurvature
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Set Bundle Filter Manifold
open scoped _root_.Topology ContDiff Manifold

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4SameStereographicColumnsExtendAndCommute

open S4StereographicMetric (S4 E4 sphereMap basis nativeTangent)
open S4NativeGlobalCurvature (chartOPH SmoothField coordinateField)

def ExpectedWholeB2570 : Prop :=
  ∀ (c : Bool) (x₀ : E4) (O : Set S4),
    IsOpen O → sphereMap c x₀ ∈ O →
    ∃ (U : Set E4) (W : Fin 4 → SmoothField),
      IsOpen U ∧ x₀ ∈ U ∧ MapsTo (sphereMap c) U (O ∩ (chartOPH c).source) ∧
      (∀ i : Fin 4, tsupport (fun q : S4 => W i q) ⊆ O ∩ (chartOPH c).source) ∧
      (∀ x ∈ U, ∀ i : Fin 4,
        W i (sphereMap c x) = nativeTangent c x (basis i) ∧
        coordinateField c (fun q => W i q) x = basis i) ∧
      (∀ x ∈ U, ∀ i j : Fin 4,
        VectorField.mlieBracket (𝓡 4) (fun q => W i q) (fun q => W j q)
          (sphereMap c x) = 0)

end KnotHolonomy.ProofExecution20261113.S4SameStereographicColumnsExtendAndCommute

namespace KnotHolonomy.ProofExecution20261113.S4SameStereographicColumnsExtendAndCommute

open S4StereographicMetric (S4 E4 sphereMap basis nativeTangent sphereMap_smooth)
open S4NativeGlobalCurvature
  (chartOPH SmoothField coordinateField actual_chart_derivative_inverse
    coordinate_field_transport coordinate_bracket_transport)

private theorem chart_symm_eq_sphereMap (c : Bool) : (chartOPH c).symm = sphereMap c := by
  funext x
  cases c with
  | false =>
    simpa only [chartOPH, Bool.false_eq_true, ↓reduceIte,
      RoundS4CyclicGeometry.chartZeroOPH_inverse_literal] using
      congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x
  | true =>
    simpa only [chartOPH, ↓reduceIte,
      RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal] using
      congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x

private theorem chart_target_eq_univ (c : Bool) : (chartOPH c).target = univ := by
  cases c <;> simp [chartOPH, RoundS4CyclicGeometry.chartZero_target,
    RoundS4CyclicGeometry.chartInfinity_target]

private theorem sphereMap_mem_chart_source (c : Bool) (x : E4) :
    sphereMap c x ∈ (chartOPH c).source := by
  rw [← chart_symm_eq_sphereMap c]
  exact (chartOPH c).map_target (by rw [chart_target_eq_univ]; exact mem_univ x)

private theorem chart_smooth_on (c : Bool) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (chartOPH c) (chartOPH c).source := by
  cases c with
  | false => simpa [chartOPH] using RoundS4CyclicGeometry.chartZeroOPH_smooth
  | true => simpa [chartOPH] using RoundS4CyclicGeometry.chartInfinityOPH_smooth

private theorem chart_mdifferentiable (c : Bool) :
    (chartOPH c).MDifferentiable (𝓡 4) 𝓘(ℝ, E4) := by
  constructor
  · exact (chart_smooth_on c).mdifferentiableOn (by simp)
  · rw [chart_symm_eq_sphereMap c]
    exact ((sphereMap_smooth c ∞).mdifferentiable (by simp)).mdifferentiableOn

private def flatColumn (i : Fin 4) : (x : E4) → TangentSpace 𝓘(ℝ, E4) x :=
  fun _ => basis i

private def chartColumn (c : Bool) (i : Fin 4) : (q : S4) → TangentSpace (𝓡 4) q :=
  VectorField.mpullback (𝓡 4) 𝓘(ℝ, E4) (chartOPH c) (flatColumn i)

private theorem chartColumn_smooth (c : Bool) (i : Fin 4) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4)) ∞ (T% (chartColumn c i))
      (chartOPH c).source := by
  have hflat : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (T% (flatColumn i)) := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  intro p hp
  have hc := ((chart_smooth_on c) p hp).contMDiffAt ((chartOPH c).open_source.mem_nhds hp)
  have hderiv : (mfderiv (𝓡 4) 𝓘(ℝ, E4) (chartOPH c) p).IsInvertible :=
    ⟨(chart_mdifferentiable c).mfderiv hp, rfl⟩
  exact (ContMDiffAt.mpullback_vectorField_preimage
    (hflat (chartOPH c p)) hc hderiv (by simp)).contMDiffWithinAt

private theorem chartColumn_at_sphereMap (c : Bool) (x : E4) (i : Fin 4) :
    chartColumn c i (sphereMap c x) = nativeTangent c x (basis i) := by
  have hx : x ∈ (chartOPH c).target := by rw [chart_target_eq_univ]; exact mem_univ x
  have hr := (chartOPH c).right_inv hx
  have hleft := (chart_mdifferentiable c).comp_symm_deriv hx
  have hright := (chart_mdifferentiable c).symm_comp_deriv (sphereMap_mem_chart_source c x)
  rw [chart_symm_eq_sphereMap c] at hr hleft hright
  rw [hr] at hright
  have h := ContinuousLinearMap.inverse_eq hleft hright
  exact congrArg (fun A : TangentSpace 𝓘(ℝ, E4) x →L[ℝ]
    TangentSpace (𝓡 4) (sphereMap c x) =>
      A ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (basis i))) h

private theorem nativeTangent_injective (c : Bool) (x : E4) :
    Function.Injective (nativeTangent c x) :=
  (actual_chart_derivative_inverse c x).1.injective.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective

theorem the_actual_stereographic_columns_extend_to_smooth_fields_and_commute_locally :
    ExpectedWholeB2570 := by
  intro c x₀ O hO hx₀
  let p := sphereMap c x₀
  let s := O ∩ (chartOPH c).source
  have hs : IsOpen s := hO.inter (chartOPH c).open_source
  have hp : p ∈ s := ⟨hx₀, sphereMap_mem_chart_source c x₀⟩
  obtain ⟨t, ht, htClosed, hts⟩ := exists_mem_nhds_isClosed_subset (hs.mem_nhds hp)
  have hpInt : p ∈ interior t := mem_interior_iff_mem_nhds.mpr ht
  obtain ⟨f, hfOne, hfZero, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡 4) (n := ⊤) isClosed_singleton (singleton_subset_iff.mpr hpInt)
  have hfSupport : tsupport (fun q : S4 => f q) ⊆ t := by
    apply closure_minimal _ htClosed
    intro q hq
    by_contra hqt
    exact hq (hfZero q hqt)
  let U := (sphereMap c) ⁻¹' (interior {q : S4 | f q = 1} ∩ s)
  have hU : IsOpen U :=
    (isOpen_interior.inter hs).preimage (sphereMap_smooth c ∞).continuous
  have hpOne : p ∈ interior {q : S4 | f q = 1} := by
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ q : S4 in 𝓝 p, f q = 1
    simpa only [nhdsSet_singleton] using hfOne
  let W (i : Fin 4) : SmoothField :=
    ⟨(fun q : S4 => f q) • chartColumn c i,
      f.contMDiff.contMDiffOn.smul_section_of_tsupport (chartOPH c).open_source
        (fun _ hq => (hts (hfSupport hq)).2) (chartColumn_smooth c i)⟩
  have hSupport (i : Fin 4) : tsupport (fun q : S4 => W i q) ⊆ s := by
    refine (closure_minimal ?_ htClosed).trans hts
    intro q hq
    by_contra hqt
    apply hq
    change f q • chartColumn c i q = 0
    rw [hfZero q hqt, zero_smul]
  have hRead (x : E4) (hx : x ∈ U) (i : Fin 4) :
      W i (sphereMap c x) = nativeTangent c x (basis i) ∧
        coordinateField c (fun q => W i q) x = basis i := by
    have hfx : f (sphereMap c x) = 1 :=
      interior_subset (s := {q : S4 | f q = 1}) hx.1
    have hwx : W i (sphereMap c x) = nativeTangent c x (basis i) := by
      change f (sphereMap c x) • chartColumn c i (sphereMap c x) = _
      rw [hfx, one_smul, chartColumn_at_sphereMap]
    refine ⟨hwx, nativeTangent_injective c x ?_⟩
    rw [coordinate_field_transport.2 c (fun q => W i q) x]
    exact hwx
  refine ⟨U, W, hU, ⟨hpOne, hp⟩, fun _ hx => hx.2, hSupport, hRead, ?_⟩
  intro x hx i j
  have hConst (k : Fin 4) :
      coordinateField c (fun q => W k q) =ᶠ[𝓝 x] (fun _ : E4 => basis k) :=
    mem_of_superset (hU.mem_nhds hx) (fun y hy => (hRead y hy k).2)
  have hBracket : VectorField.lieBracket ℝ
      (coordinateField c (fun q => W i q)) (coordinateField c (fun q => W j q)) x = 0 := by
    rw [(hConst i).lieBracket_vectorField_eq (hConst j)]
    simp [VectorField.lieBracket]
  rw [← (coordinate_bracket_transport c (W i) (W j) x).2, hBracket]
  simp [nativeTangent]

end KnotHolonomy.ProofExecution20261113.S4SameStereographicColumnsExtendAndCommute

