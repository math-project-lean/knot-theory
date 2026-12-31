import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCompactFormClosed
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalPieceDiffeomorphisms

/-! # Actual local inverse used for extending covectors to the old global quotient -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

def globalFormSiteCoordinates (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) : LocalBlowup :=
  ((globalLocalSiteDiffeomorph d y).symm q).val

theorem globalFormSiteCoordinates_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (globalFormSiteCoordinates d y) := by
  have hsub : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
      (fun x : globalLocalOpen d y => (x.val : LocalBlowup)) := contMDiff_subtype_val
  exact localBlowup_model_inverse_smooth.comp (hsub.comp (globalLocalSiteDiffeomorph d y).symm.contMDiff)

def globalFormSiteInverse (d : ImmersedDisk K) (y : ActualDoublePoint d) (q : GlobalBlowup d) : LocalBlowup :=
  if hq : q ∈ globalLocalSiteImage d y then globalFormSiteCoordinates d y ⟨q,hq⟩ else exceptionalPoint (northSphere 0)

theorem globalFormSiteInverse_on_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalLocalSiteImage d y) : globalFormSiteInverse d y q.val = globalFormSiteCoordinates d y q := by
  simp only [globalFormSiteInverse, q.property, dite_true]

theorem globalFormSiteInverse_smoothAt (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (globalFormSiteInverse d y) q := by
  apply (contMDiffAt_subtype_iff (U := globalLocalSiteImage d y) (x := ⟨q,hq⟩)).mp
  have he : (fun z : globalLocalSiteImage d y => globalFormSiteInverse d y z.val) = globalFormSiteCoordinates d y :=
    funext (globalFormSiteInverse_on_image d y)
  rw [he]
  exact globalFormSiteCoordinates_smooth d y ⟨q,hq⟩

theorem globalLocalSiteInclusion_mem_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) : globalLocalSiteInclusion d y x ∈ globalLocalSiteImage d y :=
  ⟨x,rfl⟩

theorem globalFormSiteInverse_inclusion (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) :
    globalFormSiteInverse d y (globalLocalSiteInclusion d y x) = x.val := by
  have hi := globalFormSiteInverse_on_image d y (globalLocalSiteDiffeomorph d y x)
  change globalFormSiteInverse d y (globalLocalSiteInclusion d y x) =
    ((globalLocalSiteDiffeomorph d y).symm (globalLocalSiteDiffeomorph d y x)).val at hi
  simpa only [Diffeomorph.symm_apply_apply] using hi

theorem globalFormSiteInverse_mem_local (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    globalFormSiteInverse d y q ∈ globalLocalOpen d y := by
  rw [globalFormSiteInverse_on_image d y ⟨q,hq⟩]
  exact ((globalLocalSiteDiffeomorph d y).symm ⟨q,hq⟩).property

theorem globalFormSiteInverse_right_inverse (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    globalLocalSiteInclusion d y ⟨globalFormSiteInverse d y q, globalFormSiteInverse_mem_local d y q hq⟩ = q := by
  have he := congrArg Subtype.val ((globalLocalSiteDiffeomorph d y).apply_symm_apply ⟨q,hq⟩)
  have hs : (⟨globalFormSiteInverse d y q, globalFormSiteInverse_mem_local d y q hq⟩ : globalLocalOpen d y) =
      (globalLocalSiteDiffeomorph d y).symm ⟨q,hq⟩ :=
    Subtype.ext (globalFormSiteInverse_on_image d y ⟨q,hq⟩)
  rw [hs]
  exact he

end KnotHolonomy.Dots.Development.ImmersedCobordism
