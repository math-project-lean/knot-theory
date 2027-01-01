import KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere

/-! Differential deck compatibility for the literal radius-preserving
normal cover. Both base points agree by the original deck_base field;
the tangent equality is obtained by differentiating this actual germ,
not by replacing the covering derivative with a separate linear map. -/
noncomputable section
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldDeckDifferential
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open NativeOrbifoldBaseDifferential

def actualDeckLinear (nu : ℕ) (k : ℤ) : Model 4 →L[ℝ] Model 4 :=
  ASDGeometry.tangentialProjection + ASDGeometry.normalInclusion.comp
    ((normalRotation (deckCircle nu k)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ASDGeometry.normalProjection)

theorem actualDeckLinear_apply (nu : ℕ) (k : ℤ) (z : Model 4) :
    actualDeckLinear nu k z = deckCoordinates nu k z := rfl

theorem actualDeckCoordinates_contDiff (nu : ℕ) (k : ℤ) :
    ContDiff ℝ ∞ (deckCoordinates nu k) := (actualDeckLinear nu k).contDiff

theorem actualDeckCoordinates_fderiv (nu : ℕ) (k : ℤ) (z : Model 4) :
    fderiv ℝ (deckCoordinates nu k) z = actualDeckLinear nu k :=
  (actualDeckLinear nu k).fderiv

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

def actualDeckOffAxis (k : ℤ) (z : OffAxisSource (G := G) nu C.chart) :
    OffAxisSource (G := G) nu C.chart :=
  ⟨deckCoordinates nu k z.val, C.deck_source k z.val z.property.1,
    by simpa only [C.deck_base k z.val z.property.1] using z.property.2⟩

theorem actualDeckOffAxis_base (k : ℤ) (z : OffAxisSource (G := G) nu C.chart) :
    coverPoint nu C.chart (actualDeckOffAxis E C k z) = coverPoint nu C.chart z := by
  apply Subtype.ext
  exact C.deck_base k z.val z.property.1

theorem actualDeckBaseExtension_germ (q₀ : ASDGeometry.Complement G)
    (k : ℤ) (z : OffAxisSource (G := G) nu C.chart) :
    (coverBaseExtension E C q₀) ∘ deckCoordinates nu k =ᶠ[𝓝 z.val] coverBaseExtension E C q₀ := by
  filter_upwards [C.offAxis_open.mem_nhds z.property] with y hy
  let yy : OffAxisSource (G := G) nu C.chart := ⟨y,hy⟩
  exact (coverBaseExtension_apply E C q₀ (actualDeckOffAxis E C k yy)).trans
    ((actualDeckOffAxis_base E C k yy).trans (coverBaseExtension_apply E C q₀ yy).symm)

theorem actualCoverTangent_deck (q₀ : ASDGeometry.Complement G)
    (k : ℤ) (z : OffAxisSource (G := G) nu C.chart) (v : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    coverTangent nu C.chart (actualDeckOffAxis E C k z)
      (fderiv ℝ (deckCoordinates nu k) z.val v) = coverTangent nu C.chart z v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let f := coverBaseExtension E C q₀
  let zz := actualDeckOffAxis E C k z
  have he := actualDeckBaseExtension_germ E C q₀ k z
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hf := (coverBaseExtension_contMDiffAt E C q₀ zz).mdifferentiableAt (by simp)
  have hk := ((actualDeckCoordinates_contDiff nu k).contMDiff z.val).mdifferentiableAt (by simp)
  rw [mfderiv_comp z.val hf hk] at hd
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) hd
  rw [mfderiv_eq_fderiv] at hv
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hv
  have hleft := coverBaseExtension_mfderiv_apply E C q₀ zz
    (fderiv ℝ (deckCoordinates nu k) z.val v)
  have hright := coverBaseExtension_mfderiv_apply E C q₀ z v
  exact hleft.symm.trans (hv.trans hright)

#print axioms actualDeckCoordinates_fderiv
#print axioms actualDeckOffAxis_base
#print axioms actualCoverTangent_deck

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldDeckDifferential
