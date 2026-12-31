import KnotHolonomy.FullContracts20261013.ASDAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularPullbackDeterminesTheActualComplementForm
import KnotHolonomy.ProofExecution20261113.OriginalModelConeTensorIsPositiveAndSmoothOffAxis

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDGeometry ASDAdjoint

open private normalCoordinatesAndNorm normalCoframe from
  KnotHolonomy.ProofExecution20261113.OriginalInnerPatchedTubeUsesTheSamePolarCoefficients
open private evaluateProjectedAngle from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAngularPullbackDeterminesTheActualComplementForm
open private base from
  KnotHolonomy.ProofExecution20261113.OriginalModelConeTensorIsPositiveAndSmoothOffAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalUniformizationPullsBackTheActualAngularAndRadialForms

/-- Read the two ordered projections after inserting an arbitrary normal pair. -/
private theorem splitPair (w : Model 4) (p : Model 2) :
    baseCoordinates (tangentialProjection w + normalInclusion p) = baseCoordinates w ∧
    normalProjection (tangentialProjection w + normalInclusion p) = p := by
  let x := tangentialProjection w + normalInclusion p
  have hc : x 0 = w 0 ∧ x 1 = w 1 ∧ x 2 = p 0 ∧ x 3 = p 1 := by
    simp [x, tangentialProjection, normalInclusion,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  constructor
  · change baseCoordinates x = _
    simp only [baseCoordinates, hc.1, hc.2.1]
  · change normalProjection x = p
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · exact (normalCoordinatesAndNorm x).1.trans hc.2.2.1
    · exact (normalCoordinatesAndNorm x).2.1.trans hc.2.2.2

private theorem pairDeterminesVector {u v : Model 4}
    (hb : baseCoordinates u = baseCoordinates v)
    (hn : normalProjection u = normalProjection v) : u = v := by
  have hb₀ := congrArg (fun t : Model 2 => t 0) hb
  have hb₁ := congrArg (fun t : Model 2 => t 1) hb
  simp [baseCoordinates, EuclideanSpace.basisFun_apply] at hb₀ hb₁
  have hn₀ : normalProjection u 0 = normalProjection v 0 :=
    congrArg (fun t : Model 2 => t 0) hn
  have hn₁ : normalProjection u 1 = normalProjection v 1 :=
    congrArg (fun t : Model 2 => t 1) hn
  rw [(normalCoordinatesAndNorm u).1, (normalCoordinatesAndNorm v).1] at hn₀
  rw [(normalCoordinatesAndNorm u).2.1, (normalCoordinatesAndNorm v).2.1] at hn₁
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact hb₀
  · exact hb₁
  · exact hn₀
  · exact hn₁

private theorem projectionZero (x : Model 4) :
    normalProjection x = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  obtain ⟨h₀, h₁, _, _⟩ := normalCoordinatesAndNorm x
  constructor
  · intro h
    rw [h] at h₀ h₁
    exact ⟨h₀.symm, h₁.symm⟩
  · rintro ⟨hx, hy⟩
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · exact h₀.trans hx
    · exact h₁.trans hy

/-- These are global identities, including at the branch locus. -/
private theorem pointCoordinates (ν : ℕ) (w : Model 4) :
    let x := normalUniformizingCoordinates ν w
    baseCoordinates x = baseCoordinates w ∧
    normalProjection x = NormalCone.coverMap ν (normalProjection w) ∧
    normalRadius x = normalRadius w ∧
    (normalProjection x = 0 ↔ normalProjection w = 0) := by
  let x := normalUniformizingCoordinates ν w
  have hs := splitPair w (NormalCone.coverMap ν (normalProjection w))
  have hn : normalProjection x = NormalCone.coverMap ν (normalProjection w) := hs.2
  have he : ‖normalProjection x‖ = ‖normalProjection w‖ := by
    rw [hn, NormalCone.coverMap_norm]
  refine ⟨hs.1, hn, ?_, ?_⟩
  · exact (normalCoordinatesAndNorm x).2.2.1.symm.trans
      (he.trans (normalCoordinatesAndNorm w).2.2.1)
  · change normalProjection x = 0 ↔ _
    rw [← norm_eq_zero, he, norm_eq_zero]

/-- Differentiate the two commutative squares separately. In particular
the normal derivative is evaluated at the projected *source* point. -/
private theorem derivativeCoordinates (ν : ℕ) (w : Model 4)
    (hw : normalProjection w ≠ 0) :
    let D := fderiv ℝ (normalUniformizingCoordinates ν) w
    ∀ v : Model 4, baseCoordinates (D v) = baseCoordinates v ∧
      normalProjection (D v) =
        fderiv ℝ (NormalCone.coverMap ν) (normalProjection w) (normalProjection v) := by
  let F := normalUniformizingCoordinates ν
  have hf : DifferentiableAt ℝ F w :=
    (normalUniformizingCoordinates_contDiffAt ν hw).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (NormalCone.coverMap ν) (normalProjection w) :=
    (NormalCone.coverMap_contDiffAt ν hw).differentiableAt (by simp)
  have hb : base ∘ F = base := funext fun z => (pointCoordinates ν z).1
  have hn : normalProjection ∘ F = NormalCone.coverMap ν ∘ normalProjection :=
    funext fun z => (pointCoordinates ν z).2.1
  have db := congrArg (fun f : Model 4 → Model 2 => fderiv ℝ f w) hb
  have dn := congrArg (fun f : Model 4 → Model 2 => fderiv ℝ f w) hn
  change fderiv ℝ (base ∘ F) w = fderiv ℝ base w at db
  change fderiv ℝ (normalProjection ∘ F) w =
    fderiv ℝ (NormalCone.coverMap ν ∘ normalProjection) w at dn
  rw [fderiv_comp w base.differentiableAt hf] at db
  simp only [base.fderiv] at db
  rw [fderiv_comp w normalProjection.differentiableAt hf,
    fderiv_comp w hc normalProjection.differentiableAt] at dn
  simp only [normalProjection.fderiv] at dn
  dsimp only
  intro v
  constructor
  · exact DFunLike.congr_fun db v
  · exact DFunLike.congr_fun dn v

private theorem derivativeInjective (ν : ℕ) (hν : 0 < ν) (w : Model 4)
    (hw : normalProjection w ≠ 0) :
    Injective (fderiv ℝ (normalUniformizingCoordinates ν) w) := by
  intro u v he
  obtain ⟨hu, hu'⟩ := derivativeCoordinates ν w hw u
  obtain ⟨hv, hv'⟩ := derivativeCoordinates ν w hw v
  apply pairDeterminesVector
  · exact hu.symm.trans ((congrArg baseCoordinates he).trans hv)
  · apply NormalCone.coverMap_fderiv_injective (Nat.ne_of_gt hν) hw
    exact hu'.symm.trans ((congrArg normalProjection he).trans hv')

/-- Differentiating the norm equality gives the radial coframe identity
with no multiplicative factor, unlike the angular coframe identity. -/
private theorem radialDerivative (ν : ℕ) (p : Model 2) (hp : p ≠ 0) (u : Model 2) :
    NormalCone.radialForm (NormalCone.coverMap ν p)
      (fderiv ℝ (NormalCone.coverMap ν) p u) = NormalCone.radialForm p u := by
  have hc : DifferentiableAt ℝ (NormalCone.coverMap ν) p :=
    (NormalCone.coverMap_contDiffAt ν hp).differentiableAt (by simp)
  have hd := (NormalCone.norm_hasFDerivAt (NormalCone.coverMap_ne_zero ν hp)).comp p
    hc.hasFDerivAt
  have he : (fun q : Model 2 => ‖q‖) ∘ NormalCone.coverMap ν =
      fun q : Model 2 => ‖q‖ := funext (NormalCone.coverMap_norm ν)
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique (NormalCone.norm_hasFDerivAt hp)) u

private theorem pullbackCoframe (ν : ℕ) (w : Model 4)
    (hw : normalProjection w ≠ 0) (v : Model 4) :
    let x := normalUniformizingCoordinates ν w
    let u := fderiv ℝ (normalUniformizingCoordinates ν) w v
    radialCoefficient x u = radialCoefficient w v ∧
    angularCoefficient x u = (ν : ℝ) * angularCoefficient w v := by
  let x := normalUniformizingCoordinates ν w
  let u := fderiv ℝ (normalUniformizingCoordinates ν) w v
  have hx : normalProjection x ≠ 0 :=
    fun h => hw ((pointCoordinates ν w).2.2.2.mp h)
  have hn : normalProjection x = NormalCone.coverMap ν (normalProjection w) :=
    (pointCoordinates ν w).2.1
  have hu : normalProjection u =
      fderiv ℝ (NormalCone.coverMap ν) (normalProjection w) (normalProjection v) :=
    (derivativeCoordinates ν w hw v).2
  change radialCoefficient x u = _ ∧ angularCoefficient x u = _
  constructor
  · rw [← (normalCoframe x u hx).1, ← (normalCoframe w v hw).1, hn, hu]
    exact radialDerivative ν _ hw _
  · rw [← evaluateProjectedAngle x u hx, ← evaluateProjectedAngle w v hw, hn, hu]
    exact NormalCone.coverMap_thetaForm ν hw _

/-- The complement condition on the image detects exactly the original
off-axis locus, even though OffAxisSource is defined via the surface. -/
private theorem sourceCriterion
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν : ℕ) (C : AdaptedNormalChart G) (w : Model 4) :
    w ∈ OffAxisSource ν C ↔
      w ∈ uniformizingSource G ν C ∧ normalProjection w ≠ 0 := by
  let x := normalUniformizingCoordinates ν w
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro hw
    have hx := (pointCoordinates ν w).2.2.2.mpr hw
    exact h.2 ((C.surface_iff x h.1).mpr ((projectionZero x).mp hx))
  · rintro ⟨h, hw⟩
    refine ⟨h, ?_⟩
    intro hs
    have hx := (projectionZero x).mpr ((C.surface_iff x h).mp hs)
    exact hw ((pointCoordinates ν w).2.2.2.mp hx)

/-- Compare the ambient velocities first. This step only uses ordinary
differentiability of the radius-preserving cover away from its axis. -/
private theorem ambientVelocity :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  ∀ (ν : ℕ) (C : AdaptedNormalChart G) (w : Model 4),
    w ∈ uniformizingSource G ν C → normalProjection w ≠ 0 →
    ∀ v : Model 4,
      (uniformizingDerivative G ν C w
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v) : Model 4) =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (normalUniformizingCoordinates ν w)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (normalUniformizingCoordinates ν w)).symm
            (fderiv ℝ (normalUniformizingCoordinates ν) w v)) := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  refine fun (ν : ℕ) (C : AdaptedNormalChart G) (w : Model 4) hs hw (v : Model 4) => ?_
  have hc := (C.smooth.contMDiffAt
    (C.chart.open_source.mem_nhds (show normalUniformizingCoordinates ν w ∈
      C.chart.source from hs))).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4)
      (normalUniformizingCoordinates ν) w :=
    ((normalUniformizingCoordinates_contDiffAt ν hw).differentiableAt
      (by simp)).mdifferentiableAt
  unfold uniformizingDerivative uniformizingMap
  rw [mfderiv_comp w hc hf, mfderiv_eq_fderiv]
  rfl

/-- Every original coordinate velocity can therefore be tested upstairs.
This uses finite dimensionality only after fixing the off-axis point. -/
private theorem liftVelocity (ν : ℕ) (hν : 0 < ν) (w : Model 4)
    (hw : normalProjection w ≠ 0) (u : Model 4) :
    ∃ v : Model 4, fderiv ℝ (normalUniformizingCoordinates ν) w v = u ∧
      baseCoordinates v = baseCoordinates u ∧
      (ν : ℝ) * angularCoefficient w v =
        angularCoefficient (normalUniformizingCoordinates ν w) u := by
  let L := fderiv ℝ (normalUniformizingCoordinates ν) w
  have hi : Injective L.toLinearMap := derivativeInjective ν hν w hw
  have hs : Surjective L.toLinearMap := LinearMap.surjective_of_injective hi
  obtain ⟨v, hv⟩ := hs u
  have he : fderiv ℝ (normalUniformizingCoordinates ν) w v = u := hv
  refine ⟨v, he, ?_, ?_⟩
  · exact (derivativeCoordinates ν w hw v).1.symm.trans (congrArg baseCoordinates he)
  · exact (pullbackCoframe ν w hw v).2.symm.trans
      (congrArg (angularCoefficient (normalUniformizingCoordinates ν w)) he)

/-- The off-axis chart differential is injective, preserves dr, and pulls
back dθ with the signed positive degree in the original ordered plane. -/
theorem normalUniformizationPullsBackTheActualAngularAndRadialForms :
∀ (ν : ℕ), 0 < ν →
  let F := normalUniformizingCoordinates ν
  (∀ w : Model 4,
    baseCoordinates (F w) = baseCoordinates w ∧
    normalProjection (F w) = NormalCone.coverMap ν (normalProjection w) ∧
    normalRadius (F w) = normalRadius w ∧
    (normalProjection (F w) = 0 ↔ normalProjection w = 0)) ∧
  (∀ w : Model 4, normalProjection w ≠ 0 →
    let D := fderiv ℝ F w
    ContDiffAt ℝ ∞ F w ∧
    Injective D ∧
    (∀ u : Model 4, ∃ v : Model 4, D v = u ∧
      baseCoordinates v = baseCoordinates u ∧
      (ν : ℝ) * angularCoefficient w v = angularCoefficient (F w) u) ∧
    ∀ v : Model 4,
      baseCoordinates (D v) = baseCoordinates v ∧
      normalProjection (D v) =
        fderiv ℝ (NormalCone.coverMap ν) (normalProjection w) (normalProjection v) ∧
      radialCoefficient (F w) (D v) = radialCoefficient w v ∧
      angularCoefficient (F w) (D v) = (ν : ℝ) * angularCoefficient w v) ∧
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ C : AdaptedNormalChart G,
      (∀ w : Model 4, w ∈ OffAxisSource ν C ↔
        w ∈ uniformizingSource G ν C ∧ normalProjection w ≠ 0) ∧
      ∀ z : OffAxisSource ν C,
        let x := F z.val
        normalProjection z.val ≠ 0 ∧
        0 < normalRadius z.val ∧
        ∃ (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
          coverPoint ν C z = normalChartPoint G C x hx hn ∧
          ∀ v : Model 4,
            (coverTangent ν C z v : Model 4) =
              normalChartVector G C x hx hn (fderiv ℝ F z.val v) := by
  intro ν hν
  refine ⟨pointCoordinates ν, ?_, ?_⟩
  · intro w hw
    refine ⟨normalUniformizingCoordinates_contDiffAt ν hw,
      derivativeInjective ν hν w hw, liftVelocity ν hν w hw, ?_⟩
    intro v
    obtain ⟨hb, hn⟩ := derivativeCoordinates ν w hw v
    exact ⟨hb, hn, pullbackCoframe ν w hw v⟩
  · intro K d G
    let _ := G.ambientCharts
    let _ := G.ambientManifold
    dsimp only
    intro C
    refine ⟨sourceCriterion G ν C, ?_⟩
    intro z
    let x := normalUniformizingCoordinates ν z.val
    have hz := ((sourceCriterion G ν C z.val).mp z.property).2
    have hr : 0 < normalRadius z.val := by
      rw [← (normalCoordinatesAndNorm z.val).2.2.1]
      exact norm_pos_iff.mpr hz
    have hx : x ∈ C.chart.source := z.property.1
    have hn : ¬ (x 2 = 0 ∧ x 3 = 0) :=
      fun h => z.property.2 ((C.surface_iff x hx).mpr h)
    have hp : coverPoint ν C z = normalChartPoint G C x hx hn := rfl
    refine ⟨hz, hr, hx, hn, hp, ?_⟩
    intro v
    let lift : ASDGeometry.Complement G → Model 4 → Model 4 :=
      fun q u => inclusionDerivativeInverse G q u
    exact congrArg₂ lift hp (ambientVelocity G ν C z.val z.property.1 hz v)

private theorem checkedExpected :
  ∀ (ν : ℕ), 0 < ν →
  let F := normalUniformizingCoordinates ν
  (∀ w : Model 4,
    baseCoordinates (F w) = baseCoordinates w ∧
    normalProjection (F w) = NormalCone.coverMap ν (normalProjection w) ∧
    normalRadius (F w) = normalRadius w ∧
    (normalProjection (F w) = 0 ↔ normalProjection w = 0)) ∧
  (∀ w : Model 4, normalProjection w ≠ 0 →
    let D := fderiv ℝ F w
    ContDiffAt ℝ ∞ F w ∧
    Injective D ∧
    (∀ u : Model 4, ∃ v : Model 4, D v = u ∧
      baseCoordinates v = baseCoordinates u ∧
      (ν : ℝ) * angularCoefficient w v = angularCoefficient (F w) u) ∧
    ∀ v : Model 4,
      baseCoordinates (D v) = baseCoordinates v ∧
      normalProjection (D v) =
        fderiv ℝ (NormalCone.coverMap ν) (normalProjection w) (normalProjection v) ∧
      radialCoefficient (F w) (D v) = radialCoefficient w v ∧
      angularCoefficient (F w) (D v) = (ν : ℝ) * angularCoefficient w v) ∧
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ C : AdaptedNormalChart G,
      (∀ w : Model 4, w ∈ OffAxisSource ν C ↔
        w ∈ uniformizingSource G ν C ∧ normalProjection w ≠ 0) ∧
      ∀ z : OffAxisSource ν C,
        let x := F z.val
        normalProjection z.val ≠ 0 ∧
        0 < normalRadius z.val ∧
        ∃ (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
          coverPoint ν C z = normalChartPoint G C x hx hn ∧
          ∀ v : Model 4,
            (coverTangent ν C z v : Model 4) =
              normalChartVector G C x hx hn (fderiv ℝ F z.val v) := normalUniformizationPullsBackTheActualAngularAndRadialForms

end KnotHolonomy.ProofExecution20261113.OriginalNormalUniformizationPullsBackTheActualAngularAndRadialForms
