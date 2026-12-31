import KnotHolonomy.Unknotting.DiagramEquivalence.EventCoordinates
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramStability
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Local planar projection of an actual geometric crossing event

The three independent event derivatives construct a genuine linear coordinate
change. The resulting actual branch difference has differential (t,u,v) ->
(u,-v,t). An inverse-function zero graph tracks its unique local projected
double pair, whose height difference has a simple zero with derivative one.
Global projection genericity and diagram equivalence are separate obligations.
-/

noncomputable section
open Set Function Filter Topology Manifold Module
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CrossingProjection

open SphereChart
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
abbrev Plane := Fin 2 → ℝ
abbrev PairDomain := ℝ × Plane

@[simp] private theorem zero_plane_vec : (![0, 0] : Plane) = 0 := by
  ext i
  fin_cases i <;> rfl

variable {K L : KnotType.Representative} (h : CrossingHomotopy K L)

/-- The actual independent event directions form a basis of coordinate three-space. -/
def eventBasis : Basis (Fin 3) ℝ R3 :=
  basisOfLinearIndependentOfCardEqFinrank h.coordinate_transverse (by simp [R3])

@[simp] theorem eventBasis_apply (i : Fin 3) :
    eventBasis h i = ![h.coordinateFirstTangent, h.coordinateSecondTangent,
      h.coordinateFirstVelocity - h.coordinateSecondVelocity] i := by
  simp [eventBasis]

/-- A genuine coordinate equivalence chosen from the actual three event derivatives. -/
def normalizingCLE : R3 ≃L[ℝ] R3 := (eventBasis h).equivFun.toContinuousLinearEquiv

private theorem normalizingCLE_frame (i j : Fin 3) :
    normalizingCLE h (![h.coordinateFirstTangent, h.coordinateSecondTangent,
      h.coordinateFirstVelocity - h.coordinateSecondVelocity] i) j = if i = j then 1 else 0 := by
  change (eventBasis h).equivFun _ j = _
  rw [← eventBasis_apply h i]
  exact (eventBasis h).equivFun_self i j

@[simp] theorem normalizingCLE_first : normalizingCLE h h.coordinateFirstTangent = ![1, 0, 0] := by
  ext j
  fin_cases j
  · simpa using normalizingCLE_frame h 0 0
  · simpa using normalizingCLE_frame h 0 1
  · simpa using normalizingCLE_frame h 0 2

@[simp] theorem normalizingCLE_second : normalizingCLE h h.coordinateSecondTangent = ![0, 1, 0] := by
  ext j
  fin_cases j
  · simpa using normalizingCLE_frame h 1 0
  · simpa using normalizingCLE_frame h 1 1
  · simpa using normalizingCLE_frame h 1 2

@[simp] theorem normalizingCLE_relative :
    normalizingCLE h (h.coordinateFirstVelocity - h.coordinateSecondVelocity) = ![0, 0, 1] := by
  ext j
  fin_cases j
  · simpa using normalizingCLE_frame h 2 0
  · simpa using normalizingCLE_frame h 2 1
  · simpa using normalizingCLE_frame h 2 2

/-- The actual normalized difference of the two prescribed event branches. -/
def difference (p : PairDomain) : R3 :=
  normalizingCLE h
    (coordinates h.coordinatePole (h.family p.1 (h.firstCurve (p.2 0))) -
      coordinates h.coordinatePole (h.family p.1 (h.secondCurve (p.2 1))))

/-- The actual planar pair equation. -/
def planeDifference (p : PairDomain) : Plane := PlanarLift.projection (difference h p)

/-- The actual relative height of the two branches. -/
def heightDifference (p : PairDomain) : ℝ := difference h p 2

@[simp] theorem difference_zero : difference h (0, 0) = 0 := by
  simp [difference, h.firstCurve_zero, h.secondCurve_zero, h.double_point]

private theorem coordinates_contDiffOn {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → KnotType.S3) (hf : ContMDiff 𝓘(ℝ, A) (𝓡 3) ∞ f) (pole : KnotType.S3) :
    ContDiffOn ℝ ∞ (fun x => coordinates pole (f x)) {x | f x ≠ pole} := by
  have hc : stereographic' 3 pole ∈ IsManifold.maximalAtlas (𝓡 3) ∞ KnotType.S3 :=
    IsManifold.subset_maximalAtlas ⟨pole, rfl⟩
  intro x hx
  have hp : f x ∈ (stereographic' 3 pole).source := by simpa using hx
  exact (euclideanCoordinates.symm.contDiff.contMDiff.contMDiffAt.comp x
    ((contMDiffAt_of_mem_maximalAtlas hc hp).comp x hf.contMDiffAt)).contDiffAt.contDiffWithinAt

private theorem branch_contMDiff (c : ℝ → Circle)
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ c) (i : Fin 2) :
    ContMDiff 𝓘(ℝ, PairDomain) (𝓡 3) ∞
      (fun p : PairDomain => h.family p.1 (c (p.2 i))) :=
  h.smooth.comp (contDiff_fst.contMDiff.prodMk
    (hc.comp (((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd).contMDiff)))

/-- The actual branch difference is smooth on an open neighborhood of the event. -/
theorem difference_smooth_near_event :
    ∃ U : Set PairDomain, IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ ∞ (difference h) U := by
  let f : PairDomain → KnotType.S3 := fun p => h.family p.1 (h.firstCurve (p.2 0))
  let g : PairDomain → KnotType.S3 := fun p => h.family p.1 (h.secondCurve (p.2 1))
  have hf := branch_contMDiff h h.firstCurve h.firstCurve_smooth 0
  have hg := branch_contMDiff h h.secondCurve h.secondCurve_smooth 1
  let U : Set PairDomain := {p | f p ≠ h.coordinatePole} ∩ {p | g p ≠ h.coordinatePole}
  refine ⟨U, (isOpen_ne_fun hf.continuous continuous_const).inter
    (isOpen_ne_fun hg.continuous continuous_const), ?_, ?_⟩
  · constructor
    · simpa [f, h.firstCurve_zero] using h.event_ne_coordinatePole
    · simpa [g, h.secondCurve_zero, ← h.double_point] using h.event_ne_coordinatePole
  · exact (normalizingCLE h).contDiff.comp_contDiffOn
      (((coordinates_contDiffOn f hf h.coordinatePole).mono inter_subset_left).sub
        ((coordinates_contDiffOn g hg h.coordinatePole).mono inter_subset_right))

/-- A globally smooth representative is constructed only as an auxiliary local germ. -/
theorem exists_smooth_difference_germ :
    ∃ D : PairDomain → R3, ContDiff ℝ ∞ D ∧ D =ᶠ[𝓝 ((0, 0) : PairDomain)] difference h := by
  obtain ⟨U, hU, h0, hD⟩ := difference_smooth_near_event h
  obtain ⟨D, hDs, -, hDeq⟩ := hD.exists_contDiff_eventuallyEq_of_finiteDimensional (hU.mem_nhds h0)
  exact ⟨D, hDs, hDeq⟩

/-- The event's actual branch difference has normalized first-branch derivative. -/
theorem difference_first_deriv :
    HasDerivAt (fun s : ℝ => difference h (0, ![s, 0])) (![1, 0, 0] : R3) 0 := by
  have hd := (normalizingCLE h).hasFDerivAt.comp_hasDerivAt 0
    (h.coordinateFirstTangent_deriv.sub_const (coordinates h.coordinatePole (h.family 0 h.second)))
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, difference, Matrix.cons_val_zero, Matrix.cons_val_one, h.secondCurve_zero,
    normalizingCLE_first] using hd

/-- The pair equation has the required negative sign on its second-branch derivative. -/
theorem difference_second_deriv :
    HasDerivAt (fun s : ℝ => difference h (0, ![0, s])) (- (![0, 1, 0] : R3)) 0 := by
  have hd := (normalizingCLE h).hasFDerivAt.comp_hasDerivAt 0
    (h.coordinateSecondTangent_deriv.const_sub (coordinates h.coordinatePole (h.family 0 h.first)))
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, difference, Matrix.cons_val_zero, Matrix.cons_val_one, h.firstCurve_zero,
    map_neg, normalizingCLE_second, Pi.neg_apply] using hd

/-- Relative time velocity becomes unit positive height, directly from the original derivative data. -/
theorem difference_time_deriv :
    HasDerivAt (fun t : ℝ => difference h (t, 0)) (![0, 0, 1] : R3) 0 := by
  have hd := (normalizingCLE h).hasFDerivAt.comp_hasDerivAt 0 h.coordinateRelativeVelocity_deriv
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, difference, Pi.zero_apply, h.firstCurve_zero, h.secondCurve_zero,
    normalizingCLE_relative] using hd


/-- The exact total differential of the normalized three-variable difference map. -/
def normalizedDifferential : PairDomain →L[ℝ] R3 :=
  ContinuousLinearMap.pi
    ![(ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane),
      -((ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)),
      ContinuousLinearMap.fst ℝ ℝ Plane]

@[simp] theorem normalizedDifferential_apply (p : PairDomain) :
    normalizedDifferential p = ![p.2 0, -p.2 1, p.1] := by
  ext i
  fin_cases i <;> simp [normalizedDifferential]

private theorem scale_firstAxis (s : ℝ) :
    s • ((0 : ℝ), (![1, 0] : Plane)) = (0, ![s, 0]) := by
  apply Prod.ext
  · simp
  · ext i
    fin_cases i <;> simp

private theorem scale_secondAxis (s : ℝ) :
    s • ((0 : ℝ), (![0, 1] : Plane)) = (0, ![0, s]) := by
  apply Prod.ext
  · simp
  · ext i
    fin_cases i <;> simp

private theorem hasDerivAt_vector {D : PairDomain → R3} (hD : ContDiff ℝ ∞ D)
    (v : PairDomain) :
    HasDerivAt (fun s : ℝ => D (s • v)) (fderiv ℝ D (0, 0) v) 0 := by
  have hd : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have ho : HasFDerivAt D (fderiv ℝ D (0, 0)) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact (hD.differentiable (by simp) (0, 0)).hasFDerivAt
  simpa only [Function.comp_def] using ho.comp_hasDerivAt 0 hd

/-- Every smooth representative of the actual difference germ has the exact normalized differential. -/
theorem smooth_difference_germ_hasFDerivAt {D : PairDomain → R3}
    (hD : ContDiff ℝ ∞ D) (heq : D =ᶠ[𝓝 ((0, 0) : PairDomain)] difference h) :
    HasFDerivAt D normalizedDifferential (0, 0) := by
  have htime : fderiv ℝ D (0, 0) (1, 0) = (![0, 0, 1] : R3) := by
    have he : (fun s : ℝ => D (s, 0)) =ᶠ[𝓝 0] (fun s : ℝ => difference h (s, 0)) :=
      heq.comp_tendsto (by simpa using (show ContinuousAt (fun s : ℝ => (s, (0 : Plane))) 0 by fun_prop).tendsto)
    have hd := (difference_time_deriv h).congr_of_eventuallyEq he
    have hv := hasDerivAt_vector hD ((1 : ℝ), (0 : Plane))
    have hv' : HasDerivAt (fun s : ℝ => D (s, 0)) (fderiv ℝ D (0, 0) (1, 0)) 0 := by
      simpa using hv
    exact hv'.unique hd
  have hfirst : fderiv ℝ D (0, 0) (0, ![1, 0]) = (![1, 0, 0] : R3) := by
    have he : (fun s : ℝ => D (0, ![s, 0])) =ᶠ[𝓝 0] (fun s : ℝ => difference h (0, ![s, 0])) :=
      heq.comp_tendsto (by simpa using (show ContinuousAt (fun s : ℝ => ((0 : ℝ), (![s, 0] : Plane))) 0 by fun_prop).tendsto)
    have hd := (difference_first_deriv h).congr_of_eventuallyEq he
    have hv := hasDerivAt_vector hD ((0 : ℝ), (![1, 0] : Plane))
    rw [show (fun s : ℝ => D (s • ((0 : ℝ), (![1, 0] : Plane)))) =
      (fun s : ℝ => D (0, ![s, 0])) by funext s; rw [scale_firstAxis]] at hv
    exact hv.unique hd
  have hsecond : fderiv ℝ D (0, 0) (0, ![0, 1]) = - (![0, 1, 0] : R3) := by
    have he : (fun s : ℝ => D (0, ![0, s])) =ᶠ[𝓝 0] (fun s : ℝ => difference h (0, ![0, s])) :=
      heq.comp_tendsto (by simpa using (show ContinuousAt (fun s : ℝ => ((0 : ℝ), (![0, s] : Plane))) 0 by fun_prop).tendsto)
    have hd := (difference_second_deriv h).congr_of_eventuallyEq he
    have hv := hasDerivAt_vector hD ((0 : ℝ), (![0, 1] : Plane))
    rw [show (fun s : ℝ => D (s • ((0 : ℝ), (![0, 1] : Plane)))) =
      (fun s : ℝ => D (0, ![0, s])) by funext s; rw [scale_secondAxis]] at hv
    exact hv.unique hd
  have hlin : fderiv ℝ D (0, 0) = normalizedDifferential := by
    apply ContinuousLinearMap.ext
    intro p
    ext i
    have hp : p = p.1 • ((1 : ℝ), (0 : Plane)) +
        p.2 0 • ((0 : ℝ), (![1, 0] : Plane)) + p.2 1 • ((0 : ℝ), (![0, 1] : Plane)) := by
      apply Prod.ext
      · simp
      · ext j
        fin_cases j <;> simp
    conv_lhs => rw [hp]
    simp only [map_add, map_smul, htime, hfirst, hsecond, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.neg_apply, normalizedDifferential_apply]
    fin_cases i <;> simp
  simpa only [hlin] using (hD.differentiable (by simp) (0, 0)).hasFDerivAt

/-- The selected planar projection has an invertible pair differential at the actual event. -/
theorem projected_pair_differential_injective :
    Injective (PlanarLift.projection.comp (normalizedDifferential.comp (ContinuousLinearMap.inr ℝ ℝ Plane))) := by
  intro u v huv
  have h0 := congrFun huv 0
  have h1 := congrFun huv 1
  ext i
  fin_cases i
  · simpa [PlanarLift.projection, normalizedDifferential] using h0
  · simpa [PlanarLift.projection, normalizedDifferential] using h1

/-- A simple unit derivative forces exactly one local sign reversal. -/
theorem eventually_sign_of_hasDerivAt_one {f : ℝ → ℝ} (hzero : f 0 = 0)
    (hd : HasDerivAt f 1 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (0 < t → 0 < f t) ∧ (t < 0 → f t < 0) ∧ (f t = 0 ↔ t = 0) := by
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < f t / t := by
    have hh := hd.tendsto_slope_zero.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    simpa [hzero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hh
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < f t / t := by
    simpa only [mem_compl_iff, mem_singleton_iff] using eventually_nhdsWithin_iff.mp hp
  filter_upwards [hn] with t ht
  have hpos : 0 < t → 0 < f t := fun hp => (div_pos_iff_of_pos_right hp).mp (ht hp.ne')
  have hneg : t < 0 → f t < 0 := by
    intro hn
    rcases div_pos_iff.mp (ht hn.ne) with hh | hh
    · linarith [hh.2]
    · exact hh.1
  refine ⟨hpos, hneg, ?_⟩
  constructor
  · intro hz
    rcases lt_trichotomy t 0 with hn | he | hp
    · linarith [hneg hn]
    · exact he
    · linarith [hpos hp]
  · rintro rfl
    exact hzero


/-- The selected actual planar event tangents are linearly independent. -/
theorem projected_event_tangents_independent :
    LinearIndependent ℝ
      ![PlanarLift.projection (normalizingCLE h h.coordinateFirstTangent),
        PlanarLift.projection (normalizingCLE h h.coordinateSecondTangent)] := by
  rw [normalizingCLE_first, normalizingCLE_second, Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Fin.sum_univ_succ, PlanarLift.projection] at h0 h1
  fin_cases i
  · exact h0
  · exact h1

/-- Actual local conclusions of the inverse-function construction at a geometric crossing.
These are constructed below from CrossingHomotopy; none is an additional input assumption. -/
structure LocalSwitchData where
  timeDomain : Set ℝ
  pairDomain : Set PairDomain
  parameters : ℝ → Plane
  time_open : IsOpen timeDomain
  time_zero : 0 ∈ timeDomain
  pair_open : IsOpen pairDomain
  pair_zero : (0, 0) ∈ pairDomain
  parameters_smooth : ContDiffOn ℝ ∞ parameters timeDomain
  parameters_zero : parameters 0 = 0
  plane_zero : ∀ t ∈ timeDomain, planeDifference h (t, parameters t) = 0
  pair_mem : ∀ t ∈ timeDomain, (t, parameters t) ∈ pairDomain
  pair_regular : ∀ t ∈ timeDomain,
    Injective (fderiv ℝ (fun u => planeDifference h (t, u)) (parameters t))
  only_pair : ∀ t u, (t, u) ∈ pairDomain → planeDifference h (t, u) = 0 → u = parameters t
  distinct : ∀ t u, (t, u) ∈ pairDomain → h.firstCurve (u 0) ≠ h.secondCurve (u 1)
  first_in_chart : ∀ t u, (t, u) ∈ pairDomain → h.family t (h.firstCurve (u 0)) ≠ h.coordinatePole
  second_in_chart : ∀ t u, (t, u) ∈ pairDomain → h.family t (h.secondCurve (u 1)) ≠ h.coordinatePole
  height_deriv : HasDerivAt (fun t => heightDifference h (t, parameters t)) 1 0
  height_pos : ∀ t ∈ timeDomain, 0 < t → 0 < heightDifference h (t, parameters t)
  height_neg : ∀ t ∈ timeDomain, t < 0 → heightDifference h (t, parameters t) < 0
  height_eq_zero_iff : ∀ t ∈ timeDomain, heightDifference h (t, parameters t) = 0 ↔ t = 0

/-- Every actual geometric single-crossing event has an unconditionally constructed local planar
switch: one smoothly tracked transverse projected pair, a simple height zero, and opposite height
orders on the two sides. The uniqueness statement concerns the stated actual branch-parameter neighborhood. -/
theorem exists_local_switch : Nonempty (LocalSwitchData h) := by
  obtain ⟨D, hD, heq⟩ := exists_smooth_difference_germ h
  have hDd := smooth_difference_germ_hasFDerivAt h hD heq
  have hDzero : D (0, 0) = 0 := heq.eq_of_nhds.trans (difference_zero h)
  let g : ℝ × Plane → Plane := fun p => PlanarLift.projection (D p)
  have hg : ContDiff ℝ ∞ g := PlanarLift.projection.contDiff.comp hD
  have hgzero : g (0, 0) = 0 := by simp [g, hDzero]
  have hgpair : HasFDerivAt (fun u : Plane => g (0, u))
      (PlanarLift.projection.comp (normalizedDifferential.comp (ContinuousLinearMap.inr ℝ ℝ Plane))) 0 := by
    exact PlanarLift.projection.hasFDerivAt.comp 0
      (hDd.comp 0 ((hasFDerivAt_const (0 : ℝ) (0 : Plane)).prodMk (hasFDerivAt_id (0 : Plane))))
  have hginj : Injective (fderiv ℝ (fun u : Plane => g (0, u)) 0) := by
    rw [hgpair.fderiv]
    exact projected_pair_differential_injective
  obtain ⟨U, V, ψ, hU, hU0, hV, hV0, hψ, hψzero, hgraph, honly⟩ :=
    DiagramStability.exists_smooth_zero_graph hg hgzero hginj
  have hψAt : ContDiffAt ℝ ∞ ψ 0 := (hψ 0 hU0).contDiffAt (hU.mem_nhds hU0)
  have hψd := (hψAt.differentiableAt (by simp)).hasDerivAt
  have hγ : ContinuousAt (fun t : ℝ => (t, ψ t)) 0 := continuousAt_id.prodMk hψAt.continuousAt
  have hγt : Tendsto (fun t : ℝ => (t, ψ t)) (𝓝 0) (𝓝 ((0, 0) : PairDomain)) := by
    simpa only [hψzero] using hγ.tendsto
  have hheightLinear :
      (ContinuousLinearMap.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).comp normalizedDifferential =
        ContinuousLinearMap.fst ℝ ℝ Plane := by
    apply ContinuousLinearMap.ext
    intro p
    simp [normalizedDifferential]
  have hheightD : HasFDerivAt (fun p : PairDomain => D p 2)
      (ContinuousLinearMap.fst ℝ ℝ Plane) (0, 0) := by
    have hh := (ContinuousLinearMap.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp (0, 0) hDd
    rw [hheightLinear] at hh
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using hh
  have hheightD' : HasFDerivAt (fun p : PairDomain => D p 2)
      (ContinuousLinearMap.fst ℝ ℝ Plane) (0, ψ 0) := by simpa only [hψzero] using hheightD
  have hheightCurve : HasDerivAt (fun t : ℝ => D (t, ψ t) 2) 1 0 := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.coe_fst'] using
      hheightD'.comp_hasDerivAt 0 ((hasDerivAt_id 0).prodMk hψd)
  have hheightEq : (fun t : ℝ => heightDifference h (t, ψ t)) =ᶠ[𝓝 0]
      (fun t : ℝ => D (t, ψ t) 2) := by
    filter_upwards [heq.comp_tendsto hγt] with t ht
    exact congrFun ht.symm 2
  have hheight : HasDerivAt (fun t : ℝ => heightDifference h (t, ψ t)) 1 0 :=
    hheightCurve.congr_of_eventuallyEq hheightEq
  have hheight0 : heightDifference h (0, ψ 0) = 0 := by
    simp [hψzero, heightDifference, difference_zero]
  have hsign := eventually_sign_of_hasDerivAt_one hheight0 hheight
  obtain ⟨W₀, hW₀eq, hW₀, hW₀0⟩ := mem_nhds_iff.mp heq
  let S : Set PairDomain := {p | h.firstCurve (p.2 0) ≠ h.secondCurve (p.2 1) ∧
    h.family p.1 (h.firstCurve (p.2 0)) ≠ h.coordinatePole ∧
    h.family p.1 (h.secondCurve (p.2 1)) ≠ h.coordinatePole}
  have hS : IsOpen S :=
    (isOpen_ne_fun
      (h.firstCurve_smooth.continuous.comp ((continuous_apply 0).comp continuous_snd))
      (h.secondCurve_smooth.continuous.comp ((continuous_apply 1).comp continuous_snd))).inter
      ((isOpen_ne_fun (branch_contMDiff h h.firstCurve h.firstCurve_smooth 0).continuous continuous_const).inter
        (isOpen_ne_fun (branch_contMDiff h h.secondCurve h.secondCurve_smooth 1).continuous continuous_const))
  have hS0 : ((0, 0) : PairDomain) ∈ S := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [h.firstCurve_zero, h.secondCurve_zero] using h.distinct
    · simpa [h.firstCurve_zero] using h.event_ne_coordinatePole
    · simpa [h.secondCurve_zero, ← h.double_point] using h.event_ne_coordinatePole
  let W := W₀ ∩ S
  have hW : IsOpen W := hW₀.inter hS
  have hW0 : ((0, 0) : PairDomain) ∈ W := ⟨hW₀0, hS0⟩
  have hgood : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ U ∧ (t, ψ t) ∈ W ∧
      ((0 < t → 0 < heightDifference h (t, ψ t)) ∧
        (t < 0 → heightDifference h (t, ψ t) < 0) ∧
        (heightDifference h (t, ψ t) = 0 ↔ t = 0)) := by
    filter_upwards [hU.mem_nhds hU0, hγt.eventually (hW.mem_nhds hW0), hsign] with t htu htw hts
    exact ⟨htu, htw, hts⟩
  obtain ⟨T, hT, hTop, hT0⟩ := mem_nhds_iff.mp hgood
  refine ⟨{
    timeDomain := T
    pairDomain := V ∩ W
    parameters := ψ
    time_open := hTop
    time_zero := hT0
    pair_open := hV.inter hW
    pair_zero := ⟨hV0, hW0⟩
    parameters_smooth := hψ.mono (fun t ht => (hT ht).1)
    parameters_zero := hψzero
    plane_zero := ?_
    pair_mem := ?_
    pair_regular := ?_
    only_pair := ?_
    distinct := ?_
    first_in_chart := ?_
    second_in_chart := ?_
    height_deriv := hheight
    height_pos := fun t ht => (hT ht).2.2.1
    height_neg := fun t ht => (hT ht).2.2.2.1
    height_eq_zero_iff := fun t ht => (hT ht).2.2.2.2 }⟩
  · intro t ht
    change PlanarLift.projection (difference h (t, ψ t)) = 0
    rw [← hW₀eq (hT ht).2.1.1]
    exact (hgraph t (hT ht).1).1
  · intro t ht
    exact ⟨(hgraph t (hT ht).1).2.1, (hT ht).2.1⟩
  · intro t ht
    have heuv : (fun u : Plane => planeDifference h (t, u)) =ᶠ[𝓝 (ψ t)]
        (fun u : Plane => g (t, u)) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hW.mem_nhds (hT ht).2.1)] with u hu
      exact (congrArg PlanarLift.projection (hW₀eq hu.1)).symm
    rw [heuv.fderiv_eq]
    exact (hgraph t (hT ht).1).2.2
  · intro t u htu hzero
    apply honly t u htu.1
    change PlanarLift.projection (D (t, u)) = 0
    rw [hW₀eq htu.2.1]
    exact hzero
  · intro t u htu
    exact htu.2.2.1
  · intro t u htu
    exact htu.2.2.2.1
  · intro t u htu
    exact htu.2.2.2.2


/-- In the proved local parameter neighborhood, the full branch difference vanishes only
at the original event and its original parameter pair. -/
theorem LocalSwitchData.difference_eq_zero_iff (d : LocalSwitchData h)
    {t : ℝ} {u : Plane} (ht : t ∈ d.timeDomain) (htu : (t, u) ∈ d.pairDomain) :
    difference h (t, u) = 0 ↔ t = 0 ∧ u = 0 := by
  constructor
  · intro hz
    have hp : planeDifference h (t, u) = 0 := by simp [planeDifference, hz]
    have hu := d.only_pair t u htu hp
    have hh : heightDifference h (t, d.parameters t) = 0 := by
      rw [← hu]
      exact congrFun hz 2
    have ht0 := (d.height_eq_zero_iff t ht).mp hh
    refine ⟨ht0, hu.trans ?_⟩
    rw [ht0, d.parameters_zero]
  · rintro ⟨rfl, rfl⟩
    exact difference_zero h


/-- The original sphere branches themselves collide only at the original local event. -/
theorem LocalSwitchData.sphere_collision_iff (d : LocalSwitchData h)
    {t : ℝ} {u : Plane} (ht : t ∈ d.timeDomain) (htu : (t, u) ∈ d.pairDomain) :
    h.family t (h.firstCurve (u 0)) = h.family t (h.secondCurve (u 1)) ↔ t = 0 ∧ u = 0 := by
  constructor
  · intro he
    apply (LocalSwitchData.difference_eq_zero_iff h d ht htu).mp
    simp [difference, he]
  · rintro ⟨rfl, rfl⟩
    simpa [h.firstCurve_zero, h.secondCurve_zero] using h.double_point

end KnotHolonomy.Unknotting.DiagramEquivalence.CrossingProjection










