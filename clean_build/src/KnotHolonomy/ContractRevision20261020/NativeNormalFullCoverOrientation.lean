import KnotHolonomy.ContractRevision20261020.NativeParameterOrientationComposition
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverOrientation
import KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness

/-! The full normal-cover orientation sign belongs to the SAME ambient
orientation. First the actual smooth adapted ambient chart pulls back the
nonvanishing top form. Its sign is locally constant, so composing that
SIGN with the actual continuous integer angle-map is smooth on the full
cover, including the axis. Off-axis it is proved to equal the original
physical orientation evaluated on the SAME coverTangent frame. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalFullCoverOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeParameterOrientation NativeParameterOrientationComposition
open NativeNormalCoverOrientation NativeAxisCurvatureUniqueness NativeCovariantCalculus
open PositiveWeightSupply

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def actualAdaptedChartOrientationCoefficient (C : ASDGeometry.AdaptedNormalChart G)
    (z : Model 4) : ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact nativeOrientationParameterCoefficient G.ambientOrientation C.chart z

theorem actualAdaptedChartOrientationCoefficient_contDiffOn
    (C : ASDGeometry.AdaptedNormalChart G) :
    ContDiffOn ℝ ∞ (actualAdaptedChartOrientationCoefficient G C) C.chart.source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  exact nativeOrientationParameterCoefficient_contDiffOn G.ambientOrientation
    C.chart C.chart.source C.chart.open_source C.smooth

theorem actualAdaptedChartOrientationCoefficient_ne_zero
    (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4) (hz : z ∈ C.chart.source) :
    actualAdaptedChartOrientationCoefficient G C z ≠ 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  have hd : C.chart.MDifferentiable 𝓘(ℝ,Model 4) (𝓡 4) :=
    ⟨C.smooth.mdifferentiableOn (by simp),C.smooth_inverse.mdifferentiableOn (by simp)⟩
  exact nativeOrientationParameterCoefficient_ne_zero G.ambientOrientation C.chart z
    ((hd.mfderiv_surjective hz).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.surjective)

def actualNormalFullCoverOrientationSign (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : Model 4) : ℝ :=
  nativeScalarOrientationSign (actualAdaptedChartOrientationCoefficient G C
    (ASDGeometry.normalUniformizingCoordinates nu z))

theorem actualNormalFullCoverOrientationSign_contDiffOn
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ContDiffOn ℝ ∞ (actualNormalFullCoverOrientationSign G nu C)
      (ASDGeometry.uniformizingSource G nu C) := by
  apply nativeScalarOrientationSign_contDiffOn (ASDGeometry.uniformizingSource_isOpen G nu C)
  · exact (actualAdaptedChartOrientationCoefficient_contDiffOn G C).continuousOn.comp
      (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousOn (fun z hz => hz)
  · intro z hz
    exact actualAdaptedChartOrientationCoefficient_ne_zero G C _ hz

theorem actualNormalFullCoverOrientationSign_sq
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4) :
    actualNormalFullCoverOrientationSign G nu C z ^ 2 = 1 := by
  unfold actualNormalFullCoverOrientationSign nativeScalarOrientationSign
  split <;> norm_num

theorem actualCoverOrientationCoefficient_eq
    (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (z : OffAxisSource (G := G) nu C) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ASDGeometry.orientationForm G (coverPoint nu C z)
      (fun i => coverTangent nu C z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      actualAdaptedChartOrientationCoefficient G C
        (ASDGeometry.normalUniformizingCoordinates nu z.val) * (nu : ℝ) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := coverPoint nu C z
  have hinc := actualComplement_inclusion_isInvertible G q
  have heq : ASDGeometry.orientationForm G q
      (fun i => coverTangent nu C z (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      nativeOrientationParameterCoefficient G.ambientOrientation
        (ASDGeometry.uniformizingMap G nu C) z.val := by
    change G.ambientOrientation.topForm (ASDGeometry.uniformizingMap G nu C z.val)
      (fun i => mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
          ((mfderiv (𝓡 4) (𝓡 4)
            (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q).inverse
            (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (ASDGeometry.uniformizingMap G nu C) z.val
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm
                (EuclideanSpace.basisFun (Fin 4) ℝ i))))) = _
    apply congrArg (G.ambientOrientation.topForm (ASDGeometry.uniformizingMap G nu C z.val))
    funext i
    exact hinc.self_apply_inverse _
  have hn : ASDGeometry.normalProjection z.val ≠ 0 := by
    have h := ((Set.ext_iff.mp (actualOffAxisSource_eq G nu C)) z.val).mp z.property
    exact h.2
  have hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) C.chart
      (ASDGeometry.normalUniformizingCoordinates nu z.val) :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds z.property.1)).mdifferentiableAt (by simp)
  have ha := (ASDGeometry.normalUniformizingCoordinates_contDiffAt nu hn).differentiableAt (by simp)
  rw [heq]
  change nativeOrientationParameterCoefficient G.ambientOrientation
      (C.chart ∘ ASDGeometry.normalUniformizingCoordinates nu) z.val = _
  rw [nativeOrientationParameterCoefficient_comp G.ambientOrientation C.chart
    (ASDGeometry.normalUniformizingCoordinates nu) z.val hf ha,
    actualNormalUniformizing_det_fderiv nu z.val hn]
  rfl

/-- The one smooth full-cover sign is the original physical sign in the
actual off-axis covering basis, with no separately chosen orientation. -/
theorem actualNormalFullCoverOrientationSign_eq_physical
    (nu : ℕ) (hnu : 0 < nu) (C : ASDGeometry.AdaptedNormalChart G)
    (z : OffAxisSource (G := G) nu C) :
    letI := G.ambientCharts; letI := G.ambientManifold
    actualNormalFullCoverOrientationSign G nu C z.val =
      nativeScalarOrientationSign (ASDGeometry.orientationForm G (coverPoint nu C z)
        (fun i => coverTangent nu C z (EuclideanSpace.basisFun (Fin 4) ℝ i))) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualCoverOrientationCoefficient_eq G nu C z,
    nativeScalarOrientationSign_mul_pos_right _ _ (by exact_mod_cast hnu)]
  rfl

#print axioms actualNormalFullCoverOrientationSign_contDiffOn
#print axioms actualCoverOrientationCoefficient_eq
#print axioms actualNormalFullCoverOrientationSign_eq_physical

end KnotHolonomy.ContractRevision20261020.NativeNormalFullCoverOrientation
