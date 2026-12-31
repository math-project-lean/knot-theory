import KnotHolonomy.Unknotting.DiagramEquivalence.Diagram
import KnotHolonomy.Unknotting.DiagramEquivalence.FiniteEvents

/-!
# Finiteness of actual transverse planar diagram crossings

Slice regularity excludes accumulation on the source diagonal. Closedness is
obtained by restricting the proved ordered-event closedness theorem to a
constant-time family. A compact angular box then reduces finiteness to the
local injectivity of the actual planar pair difference at transverse zeros.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.FiniteDiagramCrossings

def pairDifference (γ : Circle → Plane) (x : ℝ × ℝ) : Plane :=
  γ (Circle.exp x.1) - γ (Circle.exp x.2)

def angleMap (x : ℝ × ℝ) : Circle × Circle := (Circle.exp x.1, Circle.exp x.2)

private theorem continuous_angleMap : Continuous angleMap :=
  (Circle.exp.continuous.comp continuous_fst).prodMk
    (Circle.exp.continuous.comp continuous_snd)

def angleCrossings (γ : Circle → Plane) : Set (ℝ × ℝ) :=
  (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) ∩ angleMap ⁻¹' orderedDouble γ

/-- Actual non-diagonal double pairs of a regular smooth plane curve form a closed set. -/
theorem isClosed_orderedDouble {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) γ z) :
    IsClosed (orderedDouble γ) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle => γ p.2) := hγ.comp contMDiff_snd
  have he : IsClosed (orderedDoubleEvents (fun p : ℝ × Circle => γ p.2)) :=
    isClosed_orderedDoubleEvents hs (fun _ _ z => hreg z)
  have hc : Continuous (fun p : Circle × Circle => ((0 : ℝ), p)) :=
    continuous_const.prodMk continuous_id
  have hset : orderedDouble γ = (fun p : Circle × Circle => ((0 : ℝ), p)) ⁻¹'
      orderedDoubleEvents (fun p : ℝ × Circle => γ p.2) := by
    ext p
    simp [orderedDouble, orderedDoubleEvents]
  rw [hset]
  exact he.preimage hc

theorem pairDifference_contDiff {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) :
    ContDiff ℝ ∞ (pairDifference γ) :=
  (hγ.comp (contMDiff_circleExp.comp contDiff_fst.contMDiff)).contDiff.sub
    (hγ.comp (contMDiff_circleExp.comp contDiff_snd.contMDiff)).contDiff

theorem isCompact_angleCrossings {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) γ z) :
    IsCompact (angleCrossings γ) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_orderedDouble hγ hreg).preimage continuous_angleMap)

/-- The compact angular representatives cover every actual crossing. -/
theorem angleMap_image_angleCrossings (γ : Circle → Plane) :
    angleMap '' angleCrossings γ = orderedDouble γ := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · intro p hp
    refine ⟨(Complex.arg p.1, Complex.arg p.2), ?_, ?_⟩
    · constructor
      · exact ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
          ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
      · simpa only [Set.mem_preimage, angleMap, Circle.exp_arg] using hp
    · simp only [angleMap, Circle.exp_arg]

/-- Actual transversality makes the compact angular crossing set discrete, hence finite. -/
theorem finite_angleCrossings {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) γ z)
    (htrans : ∀ x : ℝ × ℝ, Circle.exp x.1 ≠ Circle.exp x.2 → pairDifference γ x = 0 →
      Surjective (fderiv ℝ (pairDifference γ) x)) :
    (angleCrossings γ).Finite := by
  apply (isCompact_angleCrossings hγ hreg).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hzero : ∀ y ∈ angleCrossings γ, pairDifference γ y = 0 :=
    fun y hy => sub_eq_zero.mpr hy.2.2
  have hs := htrans x hx.2.1 (hzero x hx)
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ Plane := by
    simp [Plane, Module.finrank_prod]
  have hi : Injective (fderiv ℝ (pairDifference γ) x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (fderiv ℝ (pairDifference γ) x).toLinearMap)).mpr hs
  obtain ⟨U, hU, hUi⟩ := exists_injOn_nhds_of_injective_fderiv (pairDifference_contDiff hγ) hi
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, hVo, ?_⟩
  ext y
  constructor
  · intro hy
    exact mem_singleton_iff.mpr (hUi (hVU hy.1) (hVU hxV)
      ((hzero y hy.2).trans (hzero x hx).symm))
  · intro hy
    obtain rfl := mem_singleton_iff.mp hy
    exact ⟨hxV, hx⟩

/-- Finiteness of actual ordered double pairs is derived, not supplied as diagram data. -/
theorem finite_orderedDouble {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (hreg : ∀ z, IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) γ z)
    (htrans : ∀ x : ℝ × ℝ, Circle.exp x.1 ≠ Circle.exp x.2 → pairDifference γ x = 0 →
      Surjective (fderiv ℝ (pairDifference γ) x)) :
    (orderedDouble γ).Finite := by
  rw [← angleMap_image_angleCrossings γ]
  exact (finite_angleCrossings hγ hreg htrans).image angleMap

/-- The diagram's tangent is the actual derivative of its local angular curve. -/
theorem angularTangent_hasDerivAt {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) (p : Circle) :
    HasDerivAt (fun s : ℝ => γ (p * Circle.exp s)) (angularTangent γ p) 0 := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (fun s : ℝ => γ (p * Circle.exp s)) :=
    hγ.comp (contMDiff_const.mul contMDiff_circleExp)
  exact (hs.contDiff.differentiable (by simp) 0).hasDerivAt

theorem pair_fderiv_first {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) (θ φ : ℝ) :
    fderiv ℝ (pairDifference γ) (θ, φ) (1, 0) = angularTangent γ (Circle.exp θ) := by
  have hp : HasDerivAt (fun s : ℝ => (θ + s, φ)) (1, 0) 0 := by
    simpa using ((hasDerivAt_const 0 θ).add (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 φ)
  have hd := ((pairDifference_contDiff hγ).differentiable (by simp) (θ + 0, φ)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hd' : HasDerivAt (fun s : ℝ => γ (Circle.exp θ * Circle.exp s) - γ (Circle.exp φ))
      (fderiv ℝ (pairDifference γ) (θ, φ) (1, 0)) 0 := by
    simpa only [Function.comp_def, pairDifference, add_zero, Circle.exp_add] using! hd
  exact hd'.unique ((angularTangent_hasDerivAt hγ (Circle.exp θ)).sub_const _)

theorem pair_fderiv_second {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) (θ φ : ℝ) :
    fderiv ℝ (pairDifference γ) (θ, φ) (0, 1) = -angularTangent γ (Circle.exp φ) := by
  have hp : HasDerivAt (fun s : ℝ => (θ, φ + s)) (0, 1) 0 := by
    simpa using (hasDerivAt_const 0 θ).prodMk ((hasDerivAt_const 0 φ).add (hasDerivAt_id 0))
  have hd := ((pairDifference_contDiff hγ).differentiable (by simp) (θ, φ + 0)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hd' : HasDerivAt (fun s : ℝ => γ (Circle.exp θ) - γ (Circle.exp φ * Circle.exp s))
      (fderiv ℝ (pairDifference γ) (θ, φ) (0, 1)) 0 := by
    simpa only [Function.comp_def, pairDifference, add_zero, Circle.exp_add] using! hd
  have hh := (hasDerivAt_const 0 (γ (Circle.exp θ))).sub (angularTangent_hasDerivAt hγ (Circle.exp φ))
  exact hd'.unique (by simpa only [Pi.sub_apply, zero_sub] using! hh)

private def signedFrame : Fin 2 → ℝ × ℝ := ![(1, 0), (0, -1)]

private theorem signedFrame_linearIndependent : LinearIndependent ℝ signedFrame := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg Prod.fst hg
  have h1 := congrArg Prod.snd hg
  simp [signedFrame, Fin.sum_univ_succ] at h0 h1
  fin_cases i <;> assumption

/-- Surjectivity of the actual pair differential implies the actual two-branch tangent condition. -/
theorem angularTangent_transverse {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (htrans : ∀ x : ℝ × ℝ, Circle.exp x.1 ≠ Circle.exp x.2 → pairDifference γ x = 0 →
      Surjective (fderiv ℝ (pairDifference γ) x))
    (c : OrderedDouble γ) :
    LinearIndependent ℝ ![angularTangent γ c.val.1, angularTangent γ c.val.2] := by
  rcases c with ⟨⟨p, q⟩, hpq, heq⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective q
  let L := fderiv ℝ (pairDifference γ) (θ, φ)
  have hs : Surjective L := htrans (θ, φ) hpq (sub_eq_zero.mpr heq)
  have hi : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Plane, Module.finrank_prod]) (f := L.toLinearMap)).mpr hs
  have hli := signedFrame_linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have hm : L.toLinearMap ∘ signedFrame =
      ![angularTangent γ (Circle.exp θ), angularTangent γ (Circle.exp φ)] := by
    funext i
    fin_cases i
    · exact pair_fderiv_first hγ θ φ
    · change L (0, -1) = angularTangent γ (Circle.exp φ)
      rw [show ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) by simp, map_neg]
      change -fderiv ℝ (pairDifference γ) (θ, φ) (0, 1) = _
      rw [pair_fderiv_second hγ θ φ, neg_neg]
  rw [hm] at hli
  exact hli
end KnotHolonomy.Unknotting.DiagramEquivalence.FiniteDiagramCrossings

