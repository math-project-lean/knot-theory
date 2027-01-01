import KnotHolonomy.ContractRevision20261020.PositiveWeightComplementDifferential
import KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness

/-! The literal original cover point is smooth off the axis and its
actual derivative is precisely the coverTangent already in the contract.
The local extension below is only an evaluation device for derivatives. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open PositiveWeightSupply NativeCurvatureUniqueness
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
  (C : OrbifoldChart E ν omega)

/-- The actual base projection of the given smooth inverse frame. -/
theorem coverPoint_contMDiff :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let O : TopologicalSpace.Opens (Model 4) :=
      ⟨OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
    ContMDiff 𝓘(ℝ,Model 4) (𝓡 4)
      ∞ (fun z : O => coverPoint ν C.chart z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := originalSmoothBundle E
  let O : TopologicalSpace.Opens (Model 4) :=
    ⟨OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
  have hframe := C.frame_inverse_smooth.comp
    (contMDiff_id.prodMk (contMDiff_const : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model)
      ∞ (fun _ : O => (0 : SU2Model))))
  exact (Bundle.contMDiff_proj E.Fiber).comp hframe

include E C in
def coverBaseExtension (q₀ : ASDGeometry.Complement G) (z : Model 4) :
    ASDGeometry.Complement G := by
  classical
  exact if hz : z ∈ OffAxisSource (G := G) ν C.chart
    then coverPoint ν C.chart ⟨z,hz⟩ else q₀

theorem coverBaseExtension_apply (q₀ : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) ν C.chart) :
    coverBaseExtension E C q₀ z.val = coverPoint ν C.chart z := by
  simp only [coverBaseExtension, dif_pos z.property]

theorem coverBaseExtension_contMDiffAt (q₀ : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) ν C.chart) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (coverBaseExtension E C q₀) z.val := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let O : TopologicalSpace.Opens (Model 4) :=
    ⟨OffAxisSource (G := G) ν C.chart, C.offAxis_open⟩
  have hsub : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞
      (fun w : O => coverBaseExtension E C q₀ w.val) (z : O) := by
    apply (coverPoint_contMDiff E C (z : O)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (coverBaseExtension_apply E C q₀)
  exact contMDiffAt_subtype_iff.mp hsub

/-- The equality uses the actual inverse inclusion derivative and the
actual radius-preserving uniformizingDerivative, as fixed in the source. -/
theorem coverBaseExtension_mfderiv (q₀ : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) ν C.chart) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (coverBaseExtension E C q₀) z.val =
      (ASDGeometry.inclusionDerivativeInverse G (coverPoint ν C.chart z)).comp
        (ASDGeometry.uniformizingDerivative G ν C.chart z.val) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := coverBaseExtension E C q₀
  let q := coverPoint ν C.chart z
  have hf := (coverBaseExtension_contMDiffAt E C q₀ z).mdifferentiableAt (by simp)
  have hq : f z.val = q := coverBaseExtension_apply E C q₀ z
  have heq : (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ∘ f
      =ᶠ[𝓝 z.val] ASDGeometry.uniformizingMap G ν C.chart := by
    filter_upwards [C.offAxis_open.mem_nhds z.property] with w hw
    simp [f, coverBaseExtension, hw, coverPoint]
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  have hi := (actualComplement_inclusion_contMDiff G (f z.val)).mdifferentiableAt (by simp)
  rw [mfderiv_comp z.val hi hf] at hd
  have hinv := actualComplement_inclusion_isInvertible G q
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L => L v) hd
  change (mfderiv (𝓡 4) (𝓡 4)
    (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) (f z.val))
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z.val v) =
        ASDGeometry.uniformizingDerivative G ν C.chart z.val v at hv
  rw [hq] at hv
  exact (hinv.inverse_apply_self _).symm.trans (congrArg
    (ASDGeometry.inclusionDerivativeInverse G q) hv)

theorem coverBaseExtension_mfderiv_apply (q₀ : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) ν C.chart) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (coverBaseExtension E C q₀) z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        coverTangent ν C.chart z v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [coverBaseExtension_mfderiv E C q₀ z]
  rfl

#print axioms coverBaseExtension_mfderiv
#print axioms coverBaseExtension_mfderiv_apply

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
