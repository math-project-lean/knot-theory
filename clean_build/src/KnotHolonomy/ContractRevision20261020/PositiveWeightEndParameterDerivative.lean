import KnotHolonomy.ContractRevision20261020.PositiveWeightPositiveTimeDerivative
import KnotHolonomy.ContractRevision20261020.PositiveWeightDilationParameterIdentity
import KnotHolonomy.ContractRevision20261020.PositiveWeightConeEndPullback

/-!
The same original end inverse differentiates literal time and carries the
actual smooth normal dilation generator to (0,t).  Combining that equality
with the already attached original cone/product metric gives the actual
duality g(Z,v) = t dt(v).
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualNormalEndDerivative_snd
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) (u : Model 4) :
    (actualNormalEndDerivative G C side anchor z u).2 =
      fderiv ℝ (actualNormalChartTime G C) z u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let P := actualNormalEndParameter G C side anchor
  let T : UnitS3 × Completion.PositiveTime → ℝ := fun p => p.2.val
  have hT : ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞ T :=
    (contMDiff_subtype_val (U := Completion.positiveTimeOpen)).comp contMDiff_snd
  have hP := (actualNormalEndParameter_contMDiffAt G C side anchor hz).mdifferentiableAt
    (by simp)
  have hc := mfderiv_comp z ((hT (P z)).mdifferentiableAt (by simp)) hP
  have he : T ∘ P =ᶠ[𝓝 z] actualNormalChartTime G C := by
    filter_upwards [(actualNormalEndDomain_isOpen G C side).mem_nhds hz] with y hy
    exact actualNormalEndParameter_time G C side anchor hy
  have hv := congrArg (fun L =>
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((T ∘ P) z))
      (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u))) hc
  have hv' : fderiv ℝ (T ∘ P) z u = (actualNormalEndDerivative G C side anchor z u).2 := by
    calc
      fderiv ℝ (T ∘ P) z u =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((T ∘ P) z))
            (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) (T ∘ P) z
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) := by
        rw [mfderiv_eq_fderiv]
        rfl
      _ = mfderiv Completion.ambientEndModel 𝓘(ℝ, ℝ) T (P z)
          (mfderiv 𝓘(ℝ, Model 4) Completion.ambientEndModel P z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) := hv
      _ = _ := actualEndTime_mfderiv (P z) _
  rw [he.fderiv_eq] at hv'
  exact hv'.symm

theorem actualNormalEndDerivative_fst
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) (u : Model 4) :
    mfderiv 𝓘(ℝ, Model 4) (𝓡 3)
      (fun y => (actualNormalEndParameter G C side anchor y).1) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) =
      (actualNormalEndDerivative G C side anchor z u).1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (mfderiv 𝓘(ℝ, Model 4) (𝓡 3)
    (Prod.fst ∘ actualNormalEndParameter G C side anchor) z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) = _
  rw [mfderiv_comp z ((contMDiffAt_fst (n := ∞)).mdifferentiableAt (by simp))
    ((actualNormalEndParameter_contMDiffAt G C side anchor hz).mdifferentiableAt (by simp)),
    mfderiv_fst]
  rfl

/-- A curve chain rule in model representatives, retaining the genuine
sphere tangent marker until the outer model cast is applied. -/
theorem actualSphereCoordinate_curve_chain
    {f : Model 4 → UnitS3} {z v : Model 4} {γ : ℝ → Model 4}
    (hf : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) f z)
    (hγ : HasDerivAt γ v 0) (hbase : γ 0 = z) :
    (tangentSpaceCastModel (𝓡 3) (f (γ 0)))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ γ) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) =
    (tangentSpaceCastModel (𝓡 3) (f z))
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 3) f z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) := by
  subst z
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) γ 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ 0)).symm v := by
    rw [mfderiv_eq_fderiv, hγ.hasFDerivAt.fderiv]
    simp
  rw [mfderiv_comp 0 hf hγ.differentiableAt.mdifferentiableAt]
  exact congrArg (fun w : TangentSpace 𝓘(ℝ, Model 4) (γ 0) =>
    (tangentSpaceCastModel (𝓡 3) (f (γ 0)))
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 3) f (γ 0) w)) hvel

theorem actualNormalEndDerivative_dilation_fst_zero
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    (actualNormalEndDerivative G C side anchor z
      (actualNormalDilationField G C side anchor z)).1 = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let f : Model 4 → UnitS3 := fun y => (actualNormalEndParameter G C side anchor y).1
  let γ : ℝ → Model 4 := fun r => actualNormalDilation G C side anchor (z, r)
  have hf : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) f z :=
    (contMDiffAt_fst.comp z
      (actualNormalEndParameter_contMDiffAt G C side anchor hz)).mdifferentiableAt (by simp)
  have he : f ∘ γ =ᶠ[𝓝 (0 : ℝ)] (fun _ => f z) := by
    filter_upwards [actualNormalDilation_parameter_eventually G C side anchor hz] with r hr
    have h := congrArg Prod.fst hr
    simpa only [f, γ, Function.comp_apply, actualEndDilationParameter] using h
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 3))
  rw [mfderiv_const, ContinuousLinearMap.comp_zero] at hd
  have hv := actualSphereCoordinate_curve_chain (γ := γ) hf
    (actualNormalDilation_curve_hasDerivAt G C side anchor hz)
    (actualNormalDilation_zero G C side anchor hz)
  have hleft : (tangentSpaceCastModel (𝓡 3) (f (γ 0)))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ γ) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) = 0 := by
    rw [hd]
    rfl
  have hzero : mfderiv 𝓘(ℝ, Model 4) (𝓡 3) f z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
        (actualNormalDilationField G C side anchor z)) = 0 := by
    apply (tangentSpaceCastModel (𝓡 3) (f z)).injective
    exact hv.symm.trans hleft
  exact (actualNormalEndDerivative_fst G C side anchor hz
    (actualNormalDilationField G C side anchor z)).symm.trans hzero

theorem actualNormalEndDerivative_dilation
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    actualNormalEndDerivative G C side anchor z (actualNormalDilationField G C side anchor z) =
      (0, actualNormalChartTime G C z) := by
  apply Prod.ext
  · exact actualNormalEndDerivative_dilation_fst_zero G C side anchor hz
  · rw [actualNormalEndDerivative_snd G C side anchor hz,
      actualNormalDilationField_time_derivative G C side anchor hz]

theorem actualPatchedConeInner_zero_left
    (J : Representative) (nu : ℝ)
    (p : KnotHolonomy.Family.KnotComplement.Complement J)
    (v : TangentSpace (𝓡 3) p) :
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner J nu p 0 v = 0 := by
  simpa only [zero_smul, zero_mul] using
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner_smul_left J nu 0 p 0 v

/-- Actual radial-energy duality obtained from the very same original
metric's cone and product forms at each literal t > 1 point. -/
theorem actualConeTensor_dilation_duality
    {nu : ℕ} (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G nu D) (s : Completion.Surface d) (side : Bool)
    (anchor : actualNormalEndOpen G (D.normalCharts s) side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G (D.normalCharts s) side)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (ht : 1 < actualNormalChartTime G (D.normalCharts s) z) (v : Model 4) :
    ASDGeometry.coneTensor nu (D.surfaceMetrics s) (D.normalConnections s) z
      (actualNormalDilationField G (D.normalCharts s) side anchor z) v =
      actualNormalChartTime G (D.normalCharts s) z *
        fderiv ℝ (actualNormalChartTime G (D.normalCharts s)) z v := by
  have hpull := actualConeTensor_eq_end_pullback G D hD s side anchor hz hn ht
    (actualNormalDilationField G (D.normalCharts s) side anchor z) v
  dsimp only at hpull
  rw [actualNormalEndDerivative_dilation G (D.normalCharts s) side anchor hz] at hpull
  simp only [ASDGeometry.endSpatialVector, map_zero, actualPatchedConeInner_zero_left,
    add_zero] at hpull
  rw [actualNormalEndDerivative_snd G (D.normalCharts s) side anchor hz] at hpull
  exact hpull

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
