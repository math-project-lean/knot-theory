import KnotHolonomy.Unknotting.DiagramEquivalence.CompactSupportFlow
import TauCeti.Analysis.ODE.GlobalSolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Actual globally defined flows of compactly supported time-dependent fields

Autonomization adds a clock with derivative one. Compact support of the
original field gives a global Lipschitz bound; the ODE global solution proves
completeness, and the manifold flow theorem supplies joint smoothness.
-/

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.Unknotting.DiagramEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z) (hcompact : HasCompactSupport Z)

private def normedClockField (p : ℝ × E) : ℝ × E := (1, Z p)

include hZ hcompact

omit [FiniteDimensional ℝ E] in
private theorem normedClockField_lipschitz : ∃ C, LipschitzWith C (normedClockField Z) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcompact hZ (by simp)
  exact ⟨_, (LipschitzWith.const (1 : ℝ)).prodMk hC⟩

private def normedClockFlow (p : ℝ × E) : ℝ → ℝ × E :=
  ODE.globalSolution (normedClockField Z) (normedClockField_lipschitz Z hZ hcompact).choose_spec p

private theorem normedClockFlow_hasDerivAt (p : ℝ × E) (t : ℝ) :
    HasDerivAt (normedClockFlow Z hZ hcompact p)
      (normedClockField Z (normedClockFlow Z hZ hcompact p t)) t :=
  ODE.hasDerivAt_globalSolution _ _ p t

@[simp] private theorem normedClockFlow_zero (p : ℝ × E) :
    normedClockFlow Z hZ hcompact p 0 = p := ODE.globalSolution_zero _ _ p

private theorem normedClockFlow_add (p : ℝ × E) (t s : ℝ) :
    normedClockFlow Z hZ hcompact p (t + s) =
      normedClockFlow Z hZ hcompact (normedClockFlow Z hZ hcompact p t) s :=
  ODE.globalSolution_add _ _ p t s

private theorem normedClockFlow_fst (p : ℝ × E) (t : ℝ) :
    (normedClockFlow Z hZ hcompact p t).1 = p.1 + t := by
  have hd : ∀ s, HasDerivAt (fun r => (normedClockFlow Z hZ hcompact p r).1 - r) 0 s := by
    intro s
    have hf : HasDerivAt (fun r => (normedClockFlow Z hZ hcompact p r).1) 1 s :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s
        (normedClockFlow_hasDerivAt Z hZ hcompact p s)
    convert hf.sub (hasDerivAt_id s) using 1 <;> first | rfl | simp
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [normedClockFlow_zero, sub_zero] at he
  linarith

private def normedClockTangent (p : ℝ × E) : TangentSpace 𝓘(ℝ, ℝ × E) p :=
  normedClockField Z p

omit hcompact [FiniteDimensional ℝ E] in
private theorem normedClockTangent_smooth :
    ContMDiff 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ × E)).tangent ∞
      (fun p => (⟨p, normedClockTangent Z p⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E))) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.prodMk hZ)

set_option backward.isDefEq.respectTransparency false in
private theorem normedClockFlow_isMIntegralCurve (p : ℝ × E) :
    IsMIntegralCurve (normedClockFlow Z hZ hcompact p) (normedClockTangent Z) := by
  intro t
  exact (normedClockFlow_hasDerivAt Z hZ hcompact p t).hasFDerivAt.hasMFDerivAt

private theorem normedClockTangent_complete (p : ℝ × E) :
    maximalIntegralCurveInterval (normedClockTangent Z) p = univ := by
  apply (maximalIntegralCurveInterval_eq_univ_iff
    ((normedClockTangent_smooth Z hZ).of_le (by simp))).mpr
  exact ⟨normedClockFlow Z hZ hcompact p, normedClockFlow_zero Z hZ hcompact p,
    normedClockFlow_isMIntegralCurve Z hZ hcompact p⟩

private theorem normedClockFlow_eq_maximal (p : ℝ × E) :
    normedClockFlow Z hZ hcompact p = maximalIntegralCurve (normedClockTangent Z) p := by
  have hv := (normedClockTangent_smooth Z hZ).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hm : IsMIntegralCurve (maximalIntegralCurve (normedClockTangent Z) p)
      (normedClockTangent Z) := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← normedClockTangent_complete Z hZ hcompact p]
    exact isMIntegralCurveOn_maximalIntegralCurve hv
  apply isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hv
    (normedClockFlow_isMIntegralCurve Z hZ hcompact p) hm (t₀ := 0)
  rw [normedClockFlow_zero, maximalIntegralCurve_zero_of_complete _
    (normedClockTangent_complete Z hZ hcompact)]

private theorem normedClockFlow_contDiff :
    ContDiff ℝ ∞ (fun q : (ℝ × E) × ℝ => normedClockFlow Z hZ hcompact q.1 q.2) := by
  have h := contMDiff_maximalIntegralCurve_of_complete (normedClockTangent Z)
    (normedClockTangent_smooth Z hZ) (normedClockTangent_complete Z hZ hcompact)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  simpa only [normedClockFlow_eq_maximal] using h.contDiff

/-- The actual solution of the time-dependent ODE, starting at time zero. -/
def normedTimeDependentFlow (t : ℝ) (x : E) : E :=
  (normedClockFlow Z hZ hcompact (0, x) t).2

def normedTimeDependentInverse (t : ℝ) (x : E) : E :=
  (normedClockFlow Z hZ hcompact (t, x) (-t)).2

theorem normedTimeDependentFlow_contDiff :
    ContDiff ℝ ∞ (fun p : ℝ × E => normedTimeDependentFlow Z hZ hcompact p.1 p.2) :=
  (normedClockFlow_contDiff Z hZ hcompact |>.comp
    ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst)).snd

theorem normedTimeDependentInverse_contDiff :
    ContDiff ℝ ∞ (fun p : ℝ × E => normedTimeDependentInverse Z hZ hcompact p.1 p.2) :=
  (normedClockFlow_contDiff Z hZ hcompact |>.comp
    (contDiff_id.prodMk contDiff_fst.neg)).snd

@[simp] theorem normedTimeDependentFlow_zero (x : E) :
    normedTimeDependentFlow Z hZ hcompact 0 x = x := by
  simp [normedTimeDependentFlow]

private theorem normedClockFlow_from_zero (t : ℝ) (x : E) :
    normedClockFlow Z hZ hcompact (0, x) t = (t, normedTimeDependentFlow Z hZ hcompact t x) := by
  apply Prod.ext
  · simpa using normedClockFlow_fst Z hZ hcompact (0, x) t
  · rfl

private theorem normedClockFlow_to_zero (t : ℝ) (x : E) :
    normedClockFlow Z hZ hcompact (t, x) (-t) =
      (0, normedTimeDependentInverse Z hZ hcompact t x) := by
  apply Prod.ext
  · simpa using normedClockFlow_fst Z hZ hcompact (t, x) (-t)
  · rfl

theorem normedTimeDependentInverse_flow (t : ℝ) (x : E) :
    normedTimeDependentInverse Z hZ hcompact t (normedTimeDependentFlow Z hZ hcompact t x) = x := by
  change (normedClockFlow Z hZ hcompact (t, normedTimeDependentFlow Z hZ hcompact t x) (-t)).2 = x
  rw [← normedClockFlow_from_zero, ← normedClockFlow_add, add_neg_cancel, normedClockFlow_zero]

theorem normedTimeDependentFlow_inverse (t : ℝ) (x : E) :
    normedTimeDependentFlow Z hZ hcompact t (normedTimeDependentInverse Z hZ hcompact t x) = x := by
  change (normedClockFlow Z hZ hcompact (0, normedTimeDependentInverse Z hZ hcompact t x) t).2 = x
  rw [← normedClockFlow_to_zero, ← normedClockFlow_add, neg_add_cancel, normedClockFlow_zero]

/-- The actual ambient diffeotopy generated by a compactly supported jointly smooth
finite-dimensional time-dependent vector field. No completeness assumption is added. -/
def normedTimeDependentFlowDiffeotopy : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E := by
  have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : unitInterval × E => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hp : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
      (fun p : unitInterval × E => ((p.1 : ℝ), p.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨ht, contMDiff_snd⟩
  refine
    { toDiffeomorph :=
        { toEquiv :=
            { toFun := fun p => (p.1, normedTimeDependentFlow Z hZ hcompact p.1 p.2)
              invFun := fun p => (p.1, normedTimeDependentInverse Z hZ hcompact p.1 p.2)
              left_inv := fun p => Prod.ext rfl (normedTimeDependentInverse_flow Z hZ hcompact p.1 p.2)
              right_inv := fun p => Prod.ext rfl (normedTimeDependentFlow_inverse Z hZ hcompact p.1 p.2) }
          contMDiff_toFun := contMDiff_fst.prodMk
            ((normedTimeDependentFlow_contDiff Z hZ hcompact).comp_contMDiff hp)
          contMDiff_invFun := contMDiff_fst.prodMk
            ((normedTimeDependentInverse_contDiff Z hZ hcompact).comp_contMDiff hp) }
      fst_apply := fun _ => rfl
      snd_apply_zero' := normedTimeDependentFlow_zero Z hZ hcompact }

@[simp] theorem normedTimeDependentFlowDiffeotopy_apply (t : unitInterval) (x : E) :
    normedTimeDependentFlowDiffeotopy Z hZ hcompact (t, x) =
      normedTimeDependentFlow Z hZ hcompact t x := rfl

/-- The actual derivative equals the prescribed time-dependent vector field at every real time. -/
theorem normedTimeDependentFlow_hasDerivAt (x : E) (t : ℝ) :
    HasDerivAt (fun s => normedTimeDependentFlow Z hZ hcompact s x)
      (Z (t, normedTimeDependentFlow Z hZ hcompact t x)) t := by
  have h := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t
    (normedClockFlow_hasDerivAt Z hZ hcompact (0, x) t)
  change HasDerivAt (fun s => normedTimeDependentFlow Z hZ hcompact s x)
    (Z (normedClockFlow Z hZ hcompact (0, x) t)) t at h
  rw [normedClockFlow_from_zero] at h
  exact h

/-- Every global solution of the actual time-dependent ODE agrees with the constructed flow. -/
theorem normedTimeDependentFlow_eq_solution {γ : ℝ → E} {x : E}
    (hγ : ∀ t, HasDerivAt γ (Z (t, γ t)) t) (hγ0 : γ 0 = x) (t : ℝ) :
    normedTimeDependentFlow Z hZ hcompact t x = γ t := by
  have hd : ∀ t, HasDerivAt (fun s => (s, γ s))
      (normedClockField Z (t, γ t)) t := fun t => (hasDerivAt_id t).prodMk (hγ t)
  have he := ODE.eq_globalSolution (normedClockField Z)
    (normedClockField_lipschitz Z hZ hcompact).choose_spec hd
  have ht := congrArg (fun f : ℝ → ℝ × E => (f t).2) he
  simpa only [hγ0, normedTimeDependentFlow, normedClockFlow] using ht.symm

/-- One compact spatial set contains the support of the whole motion. -/
def normedTimeFlowSupport : Set E := Prod.snd '' tsupport Z

omit hZ [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem normedTimeFlowSupport_isCompact : IsCompact (normedTimeFlowSupport Z) :=
  hcompact.image continuous_snd

/-- Outside the projection of the actual support of Z, the entire flow is the identity. -/
theorem normedTimeDependentFlow_eq_self {x : E} (hx : x ∉ normedTimeFlowSupport Z) (t : ℝ) :
    normedTimeDependentFlow Z hZ hcompact t x = x := by
  apply normedTimeDependentFlow_eq_solution Z hZ hcompact (γ := fun _ => x)
  · intro s
    have hz : Z (s, x) = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs => hx ⟨(s, x), hs, rfl⟩)
    rw [hz]
    exact hasDerivAt_const s x
  · rfl

end KnotHolonomy.Unknotting.DiagramEquivalence




