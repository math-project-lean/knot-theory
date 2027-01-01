import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16BracketDictionary
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16SkewCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

def originalHilbertConjugate (L : ActualModelEnd) : HilbertSU2 →ₗ[ℝ] HilbertSU2 :=
  nativeHilbertEquiv.toLinearMap.comp (L.toLinearMap.comp nativeHilbertEquiv.symm.toLinearMap)

theorem originalHilbertConjugate_skew (L : ActualModelEnd)
    (hL : ∀ a b : AdjointModel, inner ℝ (L a) b + inner ℝ a (L b) = 0) :
    ∀ a b : HilbertSU2, inner ℝ (originalHilbertConjugate L a) b +
      inner ℝ a (originalHilbertConjugate L b) = 0 := by
  intro a b
  have h := hL (nativeHilbertEquiv.symm a) (nativeHilbertEquiv.symm b)
  rw [← nativeHilbertEquiv_inner,← nativeHilbertEquiv_inner] at h
  simpa only [originalHilbertConjugate,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe,LinearEquiv.apply_symm_apply] using h

theorem actualModel_skew_is_inner (L : ActualModelEnd)
    (hL : ∀ a b : AdjointModel, inner ℝ (L a) b + inner ℝ a (L b) = 0) :
    ∃ w : AdjointModel, ∀ a : AdjointModel, L a = actualModelBracket w a := by
  obtain ⟨w,hw⟩ := originalHilbert_skew_is_inner (originalHilbertConjugate L)
    (originalHilbertConjugate_skew L hL)
  refine ⟨nativeHilbertEquiv.symm w,?_⟩
  intro a
  apply nativeHilbertEquiv.injective
  rw [actualModelBracket_hilbert,LinearEquiv.apply_symm_apply]
  have h := hw (nativeHilbertEquiv a)
  simpa only [originalHilbertConjugate,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe,LinearEquiv.symm_apply_apply] using h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The SAME actually selected original B is a Lie derivation at EVERY native
source point, including the axis. Its original metric skewness and the exact
rank-three matrix bracket supply this conclusion; no derivation premise. -/
theorem actualReferenceCoverCoefficients_Lie_derivation (p : Completion.Surface d)
    (x : Model 4) (hx : x ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v : Model 4) (a b : AdjointModel) :
    actualReferenceCoverCoefficients S hS p x v (actualModelBracket a b) =
      actualModelBracket (actualReferenceCoverCoefficients S hS p x v a) b +
      actualModelBracket a (actualReferenceCoverCoefficients S hS p x v b) := by
  obtain ⟨w,hw⟩ := actualModel_skew_is_inner (actualReferenceCoverCoefficients S hS p x v)
    (actualReferenceCoverCoefficients_skew S hS p x hx v)
  rw [hw (actualModelBracket a b),hw a,hw b]
  exact actualModelBracket_derivation w a b

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalHilbertConjugate_skew
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualModel_skew_is_inner
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualReferenceCoverCoefficients_Lie_derivation
