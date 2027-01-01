import KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
import KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness

/-! The actual differential of a genuine atlas transition intertwines
the two original covering tangents. This follows by differentiating the
literal base-agreement germ on the off-axis source. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeAtlasTransitionDifferential
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeOrbifoldBaseDifferential

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C C' : OrbifoldChart E nu omega) (H : OrbifoldTransition E C C')

def actualTransitionOffAxis
    (z : OffAxisSource (G := G) nu C.chart) (hz : z.val ∈ H.change.source) :
    OffAxisSource (G := G) nu C'.chart :=
  ⟨H.change z.val,H.target_subset (H.change.map_source hz),by
    rw [H.base_agreement z.val hz]
    exact z.property.2⟩

theorem actualTransitionOffAxis_base
    (z : OffAxisSource (G := G) nu C.chart) (hz : z.val ∈ H.change.source) :
    coverPoint nu C'.chart (actualTransitionOffAxis E C C' H z hz) =
      coverPoint nu C.chart z := by
  apply Subtype.ext
  exact H.base_agreement z.val hz

theorem actualTransitionBaseExtension_germ (q₀ : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) nu C.chart) (hz : z.val ∈ H.change.source) :
    (coverBaseExtension E C' q₀) ∘ H.change =ᶠ[𝓝 z.val] coverBaseExtension E C q₀ := by
  filter_upwards [C.offAxis_open.mem_nhds z.property,H.change.open_source.mem_nhds hz]
    with y hy hyH
  let yy : OffAxisSource (G := G) nu C.chart := ⟨y,hy⟩
  exact (coverBaseExtension_apply E C' q₀ (actualTransitionOffAxis E C C' H yy hyH)).trans
    ((actualTransitionOffAxis_base E C C' H yy hyH).trans
      (coverBaseExtension_apply E C q₀ yy).symm)

theorem actualCoverTangent_transition (q₀ : ASDGeometry.Complement G)
    (z : OffAxisSource (G := G) nu C.chart) (hz : z.val ∈ H.change.source) (v : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    coverTangent nu C'.chart (actualTransitionOffAxis E C C' H z hz)
      (fderiv ℝ H.change z.val v) = coverTangent nu C.chart z v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let zz := actualTransitionOffAxis E C C' H z hz
  have he := actualTransitionBaseExtension_germ E C C' H q₀ z hz
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hf := (coverBaseExtension_contMDiffAt E C' q₀ zz).mdifferentiableAt (by simp)
  have hH := (H.smooth.contDiffAt (H.change.open_source.mem_nhds hz)).contMDiffAt
    |>.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (f := (H.change : Model 4 → Model 4))
    (g := coverBaseExtension E C' q₀) z.val hf hH
  have hd' := hcomp.symm.trans hd
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) hd'
  rw [mfderiv_eq_fderiv] at hv
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hv
  have hleft := coverBaseExtension_mfderiv_apply E C' q₀ zz (fderiv ℝ H.change z.val v)
  have hright := coverBaseExtension_mfderiv_apply E C q₀ z v
  exact hleft.symm.trans (hv.trans hright)

#print axioms actualTransitionBaseExtension_germ
#print axioms actualCoverTangent_transition

end KnotHolonomy.ContractRevision20261020.NativeAtlasTransitionDifferential
