import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic

/-!
# Complete flows of compactly supported tangent vector fields

An integral curve that reaches a zero of an autonomous field is constant. Consequently,
a maximal curve of a field vanishing outside a compact set remains in that set together
with its initial point. The compact-range completeness theorem then applies even when
the ambient manifold is not compact.
-/

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold J ∞ M] [BoundarylessManifold J M]
  (v : (x : M) → TangentSpace J x)
  (hv : ContMDiff J J.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle J M)))

include hv

omit [FiniteDimensional ℝ E] in
/-- A zero of a smooth field is fixed by its maximal curve, without a compactness assumption. -/
theorem maximalIntegralCurve_eq_of_zero (x : M) (hx : v x = 0) (t : ℝ) :
    maximalIntegralCurve v x t = x := by
  have hv1 : ContMDiff J J.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle J M)) :=
    hv.of_le (by simp)
  have hdom : maximalIntegralCurveInterval v x = univ :=
    (maximalIntegralCurveInterval_eq_univ_iff hv1).mpr
      ⟨fun _ ↦ x, rfl, isMIntegralCurve_const hx⟩
  have hflow : IsMIntegralCurve (maximalIntegralCurve v x) v := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← hdom]
    exact isMIntegralCurveOn_maximalIntegralCurve hv1
  have heq : maximalIntegralCurve v x = (fun _ : ℝ ↦ x) :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hv1 hflow (isMIntegralCurve_const hx)
      (maximalIntegralCurve_zero (hdom ▸ mem_univ 0))
  exact congrFun heq t

/-- If a maximal curve reaches a zero while defined, that point was its initial point. -/
theorem maximalIntegralCurve_eq_initial_of_zero {x : M} {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval v x) (hz : v (maximalIntegralCurve v x t) = 0) :
    maximalIntegralCurve v x t = x := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hv1 : ContMDiff J J.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle J M)) :=
    hv.of_le (by simp)
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval v x :=
    zero_mem_maximalIntegralCurveInterval hv1.contMDiffAt
  have hback : maximalIntegralCurve v (maximalIntegralCurve v x t) (-t) = x := by
    rw [← TauCeti.maximalIntegralCurve_add hv1 ht]
    · simpa using maximalIntegralCurve_zero h0
    · simpa using h0
  rw [maximalIntegralCurve_eq_of_zero v hv _ hz] at hback
  exact hback

/-- A compact support together with the initial point contains the whole maximal curve. -/
theorem maximalIntegralCurve_mapsTo_support_insert (K : Set M)
    (hzero : ∀ x ∉ K, v x = 0) (x : M) :
    MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x) (insert x K) := by
  intro t ht
  by_cases hK : maximalIntegralCurve v x t ∈ K
  · exact mem_insert_of_mem _ hK
  · have hEq := maximalIntegralCurve_eq_initial_of_zero v hv ht (hzero _ hK)
    exact mem_insert_iff.mpr (Or.inl hEq)

/-- A smooth field vanishing outside a compact set is complete on a possibly noncompact manifold. -/
theorem maximalIntegralCurveInterval_eq_univ_of_vanishesOutside
    (K : Set M) (hK : IsCompact K) (hzero : ∀ x ∉ K, v x = 0) (x : M) :
    maximalIntegralCurveInterval v x = univ := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hv1 : ContMDiff J J.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle J M)) :=
    hv.of_le (by simp)
  exact maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hv1
    (zero_mem_maximalIntegralCurveInterval hv1.contMDiffAt) (hK.insert x)
    (maximalIntegralCurve_mapsTo_support_insert v hv K hzero x)

/-- The closure of the nonzero locus is a compact support sufficient for completeness. -/
theorem maximalIntegralCurveInterval_eq_univ_of_compactSupport
    (hcompact : IsCompact (closure {x | v x ≠ 0})) (x : M) :
    maximalIntegralCurveInterval v x = univ := by
  apply maximalIntegralCurveInterval_eq_univ_of_vanishesOutside v hv _ hcompact
  intro y hy
  by_contra hn
  exact hy (subset_closure hn)

section CompleteFlow

variable (hcomplete : ∀ x, maximalIntegralCurveInterval v x = univ)
include hcomplete

/-- Joint smoothness of a complete smooth autonomous flow. -/
theorem contMDiff_maximalIntegralCurve_of_complete :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) J ∞
      (fun p : M × ℝ ↦ maximalIntegralCurve v p.1 p.2) := by
  have h := TauCeti.contMDiffOn_maximalIntegralCurve (v := v) (n := (⊤ : ℕ∞)) (by simp) hv
  have hdom : TauCeti.maximalIntegralCurveFlowDomain v = univ := by
    ext p
    simp [TauCeti.maximalIntegralCurveFlowDomain, hcomplete]
  rw [hdom] at h
  exact contMDiffOn_univ.mp h

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold J ∞ M] [BoundarylessManifold J M] hv in
/-- Initial value of a complete maximal flow. -/
theorem maximalIntegralCurve_zero_of_complete (x : M) :
    maximalIntegralCurve v x 0 = x :=
  maximalIntegralCurve_zero (by rw [hcomplete]; trivial)

omit [FiniteDimensional ℝ E] in
/-- The group law for a complete maximal flow. -/
theorem maximalIntegralCurve_add_of_complete (x : M) (t s : ℝ) :
    maximalIntegralCurve v x (t + s) =
      maximalIntegralCurve v (maximalIntegralCurve v x t) s := by
  apply TauCeti.maximalIntegralCurve_add (hv.of_le (by simp))
  · rw [hcomplete]
    trivial
  · rw [hcomplete]
    trivial

/-- A complete smooth autonomous flow packaged as a genuine diffeotopy. -/
def completeFlowDiffeotopy : TauCeti.Diffeotopy J ∞ M := by
  have hflow := contMDiff_maximalIntegralCurve_of_complete v hv hcomplete
  have ht : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞
      (fun p : unitInterval × M ↦ (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hneg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ -t) :=
    contDiff_neg.contMDiff
  refine
    { toDiffeomorph :=
        { toEquiv :=
            { toFun := fun p ↦ (p.1, maximalIntegralCurve v p.2 (p.1 : ℝ))
              invFun := fun p ↦ (p.1, maximalIntegralCurve v p.2 (-(p.1 : ℝ)))
              left_inv := ?_
              right_inv := ?_ }
          contMDiff_toFun := contMDiff_fst.prodMk
            (hflow.comp (contMDiff_snd.prodMk ht))
          contMDiff_invFun := contMDiff_fst.prodMk
            (hflow.comp (contMDiff_snd.prodMk (hneg.comp ht))) }
      fst_apply := fun _ ↦ rfl
      snd_apply_zero' := maximalIntegralCurve_zero_of_complete v hcomplete }
  · intro p
    refine Prod.ext rfl ?_
    change maximalIntegralCurve v (maximalIntegralCurve v p.2 (p.1 : ℝ)) (-(p.1 : ℝ)) = p.2
    rw [← maximalIntegralCurve_add_of_complete v hv hcomplete, add_neg_cancel]
    exact maximalIntegralCurve_zero_of_complete v hcomplete p.2
  · intro p
    refine Prod.ext rfl ?_
    change maximalIntegralCurve v (maximalIntegralCurve v p.2 (-(p.1 : ℝ))) (p.1 : ℝ) = p.2
    rw [← maximalIntegralCurve_add_of_complete v hv hcomplete, neg_add_cancel]
    exact maximalIntegralCurve_zero_of_complete v hcomplete p.2

@[simp]
theorem completeFlowDiffeotopy_apply (t : unitInterval) (x : M) :
    completeFlowDiffeotopy v hv hcomplete (t, x) = maximalIntegralCurve v x (t : ℝ) := rfl

end CompleteFlow

/-- A compactly supported smooth autonomous field yields an ambient diffeotopy. -/
def compactSupportFlowDiffeotopy (hcompact : IsCompact (closure {x | v x ≠ 0})) :
    TauCeti.Diffeotopy J ∞ M :=
  completeFlowDiffeotopy v hv
    (maximalIntegralCurveInterval_eq_univ_of_compactSupport v hv hcompact)

@[simp]
theorem compactSupportFlowDiffeotopy_apply
    (hcompact : IsCompact (closure {x | v x ≠ 0})) (t : unitInterval) (x : M) :
    compactSupportFlowDiffeotopy v hv hcompact (t, x) = maximalIntegralCurve v x (t : ℝ) := rfl

end KnotHolonomy.Unknotting.DiagramEquivalence

