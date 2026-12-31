import KnotHolonomy.Unknotting.DiagramEquivalence.FinitePerturbation
import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricSard
import KnotHolonomy.Unknotting.DiagramEquivalence.FiniteDiagramCrossings
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift
import KnotHolonomy.Unknotting.DiagramEquivalence.HeightIndependence

/-!
# Actual generic planar diagrams near spatial circle embeddings

Finite-dimensional spatial perturbations are projected to the actual coordinate
plane. Three concrete parameterized Sard applications produce regular curves,
transverse double points, and no triple point. Their exceptional sets are joined
by nullity, not by intersecting arbitrary dense sets.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.GenericDiagram
open FinitePerturbation
abbrev Param := VectorCoeff
abbrev SpatialCurve := Circle → Space

theorem projection_surjective : Function.Surjective PlanarLift.projection := by
  intro y
  refine ⟨![y 0, y 1, 0], ?_⟩
  ext i
  fin_cases i <;> rfl

def projectionPair : (Space × Space) →L[ℝ] (Plane × Plane) :=
  PlanarLift.projection.prodMap PlanarLift.projection

theorem projectionPair_surjective : Function.Surjective projectionPair := by
  intro y
  obtain ⟨u, hu⟩ := projection_surjective y.1
  obtain ⟨v, hv⟩ := projection_surjective y.2
  exact ⟨(u, v), Prod.ext hu hv⟩

def spaceCurve (f : SpatialCurve) (a : Param) (z : Circle) : Space := f z + vectorEval a z

def planeCurve (f : SpatialCurve) (a : Param) (z : Circle) : Plane :=
  PlanarLift.projection (spaceCurve f a z)

@[simp] theorem spaceCurve_zero (f : SpatialCurve) : spaceCurve f 0 = f := by
  funext z
  simp [spaceCurve, ← vectorEvalCLM_apply]

theorem spaceFamily_contMDiff {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContMDiff (𝓘(ℝ, Param).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun p : Param × Circle => spaceCurve f p.1 p.2) :=
  (hf.comp contMDiff_snd).add vectorEval_contMDiff

theorem spaceCurve_contMDiff {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (a : Param) : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (spaceCurve f a) := by
  have hh := (spaceFamily_contMDiff hf).comp
    (show ContMDiff (𝓡 1) (𝓘(ℝ, Param).prod (𝓡 1)) ∞ (fun z : Circle => (a, z)) from
      contMDiff_const.prodMk contMDiff_id)
  simpa only [Function.comp_def] using hh

theorem planeCurve_contMDiff {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (a : Param) : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (planeCurve f a) :=
  PlanarLift.projection.contMDiff.comp (spaceCurve_contMDiff hf a)

def full (f : SpatialCurve) (w : Param × ℝ) : Plane := planeCurve f w.1 (Circle.exp w.2)

theorem full_contDiff {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContDiff ℝ ∞ (full f) := by
  have hs := PlanarLift.projection.contMDiff.comp (spaceFamily_contMDiff hf)
  have hp : ContMDiff 𝓘(ℝ, Param × ℝ) (𝓘(ℝ, Param).prod (𝓡 1)) ∞
      (fun p : Param × ℝ => (p.1, Circle.exp p.2)) :=
    (ContinuousLinearMap.fst ℝ Param ℝ).contMDiff.prodMk
      (contMDiff_circleExp.comp (ContinuousLinearMap.snd ℝ Param ℝ).contMDiff)
  exact (hs.comp hp).contDiff

def velocity (f : SpatialCurve) (w : Param × ℝ) : Plane := fderiv ℝ (full f) w (0, 1)

theorem velocity_contDiff {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContDiff ℝ ∞ (velocity f) :=
  ((full_contDiff hf).fderiv_right (by simp)).clm_apply contDiff_const

theorem hasDerivAt_planeAngular {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (a : Param) (θ : ℝ) : HasDerivAt (fun s : ℝ => planeCurve f a (Circle.exp s))
      (velocity f (a, θ)) θ :=
  ((full_contDiff hf).differentiable (by simp) (a, θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ a).prodMk (hasDerivAt_id θ))

private theorem eval_exp_hasDerivAt (a : Param) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => vectorEval a (Circle.exp s))
      (vectorAngularDerivativeCLM (Circle.exp θ) a) θ := by
  have hlocal : HasDerivAt (fun s : ℝ => vectorEval a (Circle.exp θ * Circle.exp s))
      (vectorAngularDerivativeCLM (Circle.exp θ) a) (θ - θ) := by
    simpa using hasDerivAt_vectorEval_angular a (Circle.exp θ)
  have hi : HasDerivAt (fun s : ℝ => s - θ) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const θ
  have h := hlocal.scomp (h := fun s : ℝ => s - θ) θ hi
  convert! h using 1
  · funext s
    dsimp only [Function.comp_def]
    rw [← Circle.exp_add]
    congr 2
    ring
  · simp

/-- The angular derivative is affine in the actual finite spatial coefficients. -/
theorem velocity_eq {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (a : Param) (θ : ℝ) :
    velocity f (a, θ) = deriv (fun s : ℝ => PlanarLift.projection (f (Circle.exp s))) θ +
      PlanarLift.projection (vectorAngularDerivativeCLM (Circle.exp θ) a) := by
  have hb : ContDiff ℝ ∞ (fun s : ℝ => PlanarLift.projection (f (Circle.exp s))) :=
    (PlanarLift.projection.contMDiff.comp (hf.comp contMDiff_circleExp)).contDiff
  have hh := (hb.differentiable (by simp) θ).hasDerivAt.add
    (PlanarLift.projection.hasFDerivAt.comp_hasDerivAt θ (eval_exp_hasDerivAt a θ))
  apply (hasDerivAt_planeAngular hf a θ).unique
  simpa only [planeCurve, spaceCurve, map_add, Function.comp_def, Pi.add_apply] using! hh

def pair (f : SpatialCurve) (w : Param × (ℝ × ℝ)) : Plane :=
  planeCurve f w.1 (Circle.exp w.2.1) - planeCurve f w.1 (Circle.exp w.2.2)

def triple (f : SpatialCurve) (w : Param × (Fin 3 → ℝ)) : Plane × Plane :=
  (planeCurve f w.1 (Circle.exp (w.2 0)) - planeCurve f w.1 (Circle.exp (w.2 1)),
   planeCurve f w.1 (Circle.exp (w.2 0)) - planeCurve f w.1 (Circle.exp (w.2 2)))

theorem pair_contDiff {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContDiff ℝ ∞ (pair f) :=
  ((full_contDiff hf).comp (contDiff_fst.prodMk contDiff_snd.fst)).sub
    ((full_contDiff hf).comp (contDiff_fst.prodMk contDiff_snd.snd))

theorem triple_contDiff {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContDiff ℝ ∞ (triple f) := by
  have hs (i : Fin 3) : ContDiff ℝ ∞
      (fun w : Param × (Fin 3 → ℝ) => planeCurve f w.1 (Circle.exp (w.2 i))) :=
    (full_contDiff hf).comp (contDiff_fst.prodMk
      ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  exact ((hs 0).sub (hs 1)).prodMk ((hs 0).sub (hs 2))

def pairDomain : Set (ℝ × ℝ) := {x | Circle.exp x.1 ≠ Circle.exp x.2}
def tripleDomain : Set (Fin 3 → ℝ) := {x | Injective (fun i => Circle.exp (x i))}

private theorem affine_parameter_surjective
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Param × X → Y) (x : X) (b : Y) (L : Param →L[ℝ] Y)
    (hform : ∀ a, F (a, x) = b + L a) (hL : Function.Surjective L) (a : Param) :
    Function.Surjective (fderiv ℝ (fun q => F (q, x)) a) := by
  have he : (fun q => F (q, x)) = (fun q => b + L q) := funext hform
  have hd : HasFDerivAt (fun q : Param => b + L q) L a := by
    simpa only [Pi.add_apply, zero_add] using! (hasFDerivAt_const b a).add L.hasFDerivAt
  rw [he, hd.fderiv]
  exact hL

theorem velocity_parameter_surjective {f : SpatialCurve}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (a : Param) (θ : ℝ) :
    Surjective (fderiv ℝ (fun q => velocity f (q, θ)) a) :=
  affine_parameter_surjective _ θ _
    (PlanarLift.projection.comp (vectorAngularDerivativeCLM (Circle.exp θ)))
    (fun q => velocity_eq hf q θ)
    (projection_surjective.comp (vectorAngularDerivativeCLM_surjective _)) a

theorem pair_parameter_surjective {f : SpatialCurve} (a : Param) (x : ℝ × ℝ)
    (hx : x ∈ pairDomain) : Surjective (fderiv ℝ (fun q => pair f (q, x)) a) := by
  apply affine_parameter_surjective _ x
    (PlanarLift.projection (f (Circle.exp x.1) - f (Circle.exp x.2)))
    (PlanarLift.projection.comp (vectorPairDifferenceCLM (Circle.exp x.1) (Circle.exp x.2)))
    _ (projection_surjective.comp (vectorPairDifferenceCLM_surjective hx)) a
  intro q
  simp only [pair, planeCurve, spaceCurve, ContinuousLinearMap.comp_apply,
    vectorPairDifferenceCLM, _root_.sub_apply, vectorEvalCLM_apply, map_sub, map_add]
  abel

theorem triple_parameter_surjective {f : SpatialCurve} (a : Param) (x : Fin 3 → ℝ)
    (hx : x ∈ tripleDomain) : Surjective (fderiv ℝ (fun q => triple f (q, x)) a) := by
  apply affine_parameter_surjective _ x
    (PlanarLift.projection (f (Circle.exp (x 0)) - f (Circle.exp (x 1))),
     PlanarLift.projection (f (Circle.exp (x 0)) - f (Circle.exp (x 2))))
    (projectionPair.comp (tripleDifferenceCLM (fun i => Circle.exp (x i))))
    _ (projectionPair_surjective.comp (tripleDifferenceCLM_surjective _ hx)) a
  intro q
  apply Prod.ext <;>
    simp only [triple, planeCurve, spaceCurve, projectionPair, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_prodMap', Prod.map_apply, tripleDifferenceCLM, ContinuousLinearMap.prod_apply,
      _root_.sub_apply, vectorEvalCLM_apply, Prod.fst_add, Prod.snd_add, map_sub, map_add] <;> abel

/-- Actual parameter values with a critical zero of the indicated test map. -/
def badParameters {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Param × X → Y) (U : Set X) : Set Param :=
  Prod.fst '' {w : Param × X | w.2 ∈ U ∧ F w = 0 ∧
    ¬ Surjective (fderiv ℝ (fun x => F (w.1, x)) w.2)}

private theorem badParameters_null {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : Param × X → Y) (U : Set X) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ a x, x ∈ U → Surjective (fderiv ℝ (fun q => F (q, x)) a)) :
    (addHaar : Measure Param) (badParameters F U) = 0 := by
  apply addHaar_bad_parameters_eq_zero (ν := (addHaar : Measure Param)) hF
  intro w hwU hw0
  have hp' := hp w.1 w.2 hwU
  have hd := (hF.differentiable (by simp) w).hasFDerivAt.comp w.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2)
  dsimp only [Function.comp_def] at hd
  rw [hd.fderiv] at hp'
  intro y
  obtain ⟨a, ha⟩ := hp' y
  exact ⟨(a, 0), ha⟩

def badUnion (f : SpatialCurve) : Set Param := badParameters (velocity f) univ ∪
  (badParameters (pair f) pairDomain ∪ badParameters (triple f) tripleDomain)

theorem badUnion_null {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    (addHaar : Measure Param) (badUnion f) = 0 := by
  apply measure_union_null
  · exact badParameters_null _ _ (velocity_contDiff hf) (fun a θ _ => velocity_parameter_surjective hf a θ)
  · apply measure_union_null
    · exact badParameters_null _ _ (pair_contDiff hf) (pair_parameter_surjective (f := f))
    · exact badParameters_null _ _ (triple_contDiff hf) (triple_parameter_surjective (f := f))

/-- The actual projection is regular, has transverse double points, and has no triple points. -/
def GoodPlane (f : SpatialCurve) (a : Param) : Prop :=
  (∀ θ, velocity f (a, θ) ≠ 0) ∧
  (∀ x ∈ pairDomain, pair f (a, x) = 0 → Surjective (fderiv ℝ (fun y => pair f (a, y)) x)) ∧
  (∀ x ∈ tripleDomain, triple f (a, x) ≠ 0)

private theorem not_surjective_of_finrank_lt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (h : Module.finrank ℝ X < Module.finrank ℝ Y) (L : X →L[ℝ] Y) : ¬ Surjective L := by
  intro hL
  exact (not_le_of_gt h) (LinearMap.finrank_le_finrank_of_surjective (f := L.toLinearMap) hL)

theorem goodPlane_of_not_badUnion {f : SpatialCurve} {a : Param} (ha : a ∉ badUnion f) :
    GoodPlane f a := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ hz
    apply ha
    apply Or.inl
    refine ⟨(a, θ), ⟨mem_univ _, hz, ?_⟩, rfl⟩
    exact not_surjective_of_finrank_lt (by norm_num [Plane]) _
  · intro x hx hz
    by_contra hc
    exact ha (Or.inr (Or.inl ⟨(a, x), ⟨hx, hz, hc⟩, rfl⟩))
  · intro x hx hz
    apply ha
    apply Or.inr ∘ Or.inr
    refine ⟨(a, x), ⟨hx, hz, ?_⟩, rfl⟩
    exact not_surjective_of_finrank_lt (by norm_num [Plane, Module.finrank_prod]) _

theorem dense_goodPlane {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    Dense {a : Param | GoodPlane f a} := by
  have hd : Dense (badUnion f)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null (badUnion_null hf))
  exact hd.mono (fun a ha => goodPlane_of_not_badUnion ha)

/-- Every point of a good projected curve has a genuine injective circle differential. -/
theorem goodPlane_regular {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    {a : Param} (ha : GoodPlane f a) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (planeCurve f a) z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  exact circle_isDiffImmersionAt_of_angular_hasDerivAt (planeCurve_contMDiff hf a)
    (hasDerivAt_planeAngular hf a θ) (ha.1 θ)

theorem goodPlane_pair_transverse {f : SpatialCurve} {a : Param} (ha : GoodPlane f a)
    (x : ℝ × ℝ) (hne : Circle.exp x.1 ≠ Circle.exp x.2)
    (hx : FiniteDiagramCrossings.pairDifference (planeCurve f a) x = 0) :
    Surjective (fderiv ℝ (FiniteDiagramCrossings.pairDifference (planeCurve f a)) x) :=
  ha.2.1 x hne hx

/-- All actual planar double pairs are finite, by the compactness and IFT proof. -/
theorem goodPlane_finite_double {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    {a : Param} (ha : GoodPlane f a) : (orderedDouble (planeCurve f a)).Finite :=
  FiniteDiagramCrossings.finite_orderedDouble (planeCurve_contMDiff hf a)
    (goodPlane_regular hf ha) (goodPlane_pair_transverse ha)

/-- There is no triple of genuinely distinct source points in a good projection. -/
theorem goodPlane_noTriple {f : SpatialCurve} {a : Param} (ha : GoodPlane f a)
    (x y z : Circle) (hxy : planeCurve f a x = planeCurve f a y)
    (hxz : planeCurve f a x = planeCurve f a z) : x = y ∨ x = z ∨ y = z := by
  classical
  have hthree (p : Fin 3 → Circle) (hp : Injective p) :
      ¬ (planeCurve f a (p 0) = planeCurve f a (p 1) ∧
        planeCurve f a (p 0) = planeCurve f a (p 2)) := by
    choose θ hθ using fun i => Circle.exp_surjective (p i)
    have hi : Injective (fun i => Circle.exp (θ i)) := by simpa only [hθ] using hp
    intro h
    apply ha.2.2 θ hi
    apply Prod.ext
    · dsimp only [triple]
      rw [hθ 0, hθ 1]
      exact sub_eq_zero.mpr h.1
    · dsimp only [triple]
      rw [hθ 0, hθ 2]
      exact sub_eq_zero.mpr h.2
  by_cases h₁ : x = y
  · exact Or.inl h₁
  by_cases h₂ : x = z
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : y = z
  · exact Or.inr (Or.inr h₃)
  exfalso
  apply hthree ![x, y, z] ?_ ⟨hxy, hxz⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Pair-map regularity is the exact actual branch-tangent condition of Diagram. -/
theorem goodPlane_transverse {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    {a : Param} (ha : GoodPlane f a) (c : OrderedDouble (planeCurve f a)) :
    LinearIndependent ℝ ![angularTangent (planeCurve f a) c.val.1,
      angularTangent (planeCurve f a) c.val.2] :=
  FiniteDiagramCrossings.angularTangent_transverse (planeCurve_contMDiff hf a)
    (goodPlane_pair_transverse ha) c

/-- Arbitrarily small good coefficients can be chosen with the whole radial segment embedded. -/
theorem exists_small_generic {f : SpatialCurve}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Param, ‖a‖ < ε ∧ GoodPlane f a ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (spaceCurve f (t • a)) := by
  have hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
      (fun z : Circle => spaceCurve f 0 z) := by simpa only [spaceCurve_zero] using hf
  obtain ⟨r, hr, hball⟩ := exists_pos_radius_isSmoothEmbedding_circle
    (spaceFamily_contMDiff hf.contMDiff) hb
  obtain ⟨a, ha, hsmall⟩ := (dense_goodPlane hf.contMDiff).exists_mem_open
    (show IsOpen (Metric.ball (0 : Param) (min ε r)) from Metric.isOpen_ball)
    ⟨0, by simpa using lt_min hε hr⟩
  have hna : ‖a‖ < min ε r := by simpa [Metric.mem_ball, dist_zero_right] using hsmall
  refine ⟨a, lt_of_lt_of_le hna (min_le_left _ _), ha, ?_⟩
  intro t ht
  apply hball (t • a)
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg a) ht.2)
    (lt_of_lt_of_le hna (min_le_right _ _))

/-- The actual third coordinate of the perturbed spatial embedding. -/
def height (f : SpatialCurve) (a : Param) (z : Circle) : ℝ := spaceCurve f a z 2

theorem height_contMDiff {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (a : Param) : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (height f a) :=
  (contMDiff_pi_space.mp (spaceCurve_contMDiff hf a)) 2

/-- Spatial injectivity forces unequal third coordinates at every actual projected double pair. -/
theorem height_ne_of_double {f : SpatialCurve} {a : Param} (hi : Injective (spaceCurve f a))
    (c : OrderedDouble (planeCurve f a)) : height f a c.val.1 ≠ height f a c.val.2 := by
  intro hh
  apply c.property.1
  apply hi
  funext i
  fin_cases i
  · exact congrFun c.property.2 0
  · exact congrFun c.property.2 1
  · exact hh

/-- The independent planar Diagram is constructed from actual generic projection data.
The over choice is the actual strict third-coordinate order. -/
def diagramOfGood {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (a : Param) (ha : GoodPlane f a) (hi : Injective (spaceCurve f a)) : Diagram := by
  classical
  exact {
    curve := planeCurve f a
    smooth := planeCurve_contMDiff hf a
    regular := goodPlane_regular hf ha
    finite_double := goodPlane_finite_double hf ha
    noTriple := goodPlane_noTriple ha
    transverse := goodPlane_transverse hf ha
    «over» := fun c => decide (height f a c.val.1 > height f a c.val.2)
    over_swap := by
      intro c
      have hn := height_ne_of_double hi c
      by_cases h : height f a c.val.1 > height f a c.val.2
      · have hr : ¬ height f a c.val.2 > height f a c.val.1 := not_lt.mpr (le_of_lt h)
        simp only [swapDouble_fst, swapDouble_snd]
        simp [h, hr]
      · have hr : height f a c.val.2 > height f a c.val.1 := lt_of_le_of_ne (le_of_not_gt h) hn
        simp only [swapDouble_fst, swapDouble_snd]
        simp [h, hr]
  }

@[simp] theorem diagramOfGood_curve {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (a : Param) (ha : GoodPlane f a) (hi : Injective (spaceCurve f a)) :
    (diagramOfGood hf a ha hi).curve = planeCurve f a := rfl

/-- The constructed height is compatible with the independently defined diagram. -/
theorem diagramOfGood_compatibleHeight {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (a : Param) (ha : GoodPlane f a) (hi : Injective (spaceCurve f a)) :
    CompatibleHeight (diagramOfGood hf a ha hi) (height f a) := by
  refine ⟨height_contMDiff hf a, ?_⟩
  intro c
  simp [diagramOfGood]

/-- The diagram's planar coordinates and its actual height recover the actual spatial curve. -/
theorem diagramOfGood_lift {f : SpatialCurve} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (a : Param) (ha : GoodPlane f a) (hi : Injective (spaceCurve f a)) :
    PlanarLift.lift (diagramOfGood hf a ha hi).curve (height f a) = spaceCurve f a := by
  funext z
  funext i
  fin_cases i <;> rfl

/-- Every actual smooth spatial circle embedding has arbitrarily small genuine diagram
perturbations with a compatible actual height; the entire coefficient segment remains embedded.
This theorem makes no claim about all S³ representatives or ambient equivalence. -/
theorem exists_small_diagram {f : SpatialCurve}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (a : Param) (D : Diagram) (h : Circle → ℝ),
      ‖a‖ < ε ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (spaceCurve f (t • a))) ∧
      D.curve = planeCurve f a ∧ CompatibleHeight D h ∧
      PlanarLift.lift D.curve h = spaceCurve f a := by
  obtain ⟨a, ha, hg, hpath⟩ := exists_small_generic hf ε hε
  have he : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (spaceCurve f a) := by
    simpa using hpath 1 ⟨by norm_num, le_rfl⟩
  let hi := he.isEmbedding.injective
  exact ⟨a, diagramOfGood hf.contMDiff a hg hi, height f a, ha, hpath, rfl,
    diagramOfGood_compatibleHeight hf.contMDiff a hg hi, diagramOfGood_lift hf.contMDiff a hg hi⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.GenericDiagram



