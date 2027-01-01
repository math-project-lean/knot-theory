import P053ParallelIsometryExtension4D
import P053ParallelMetricExtension4DNative
import P053ParallelFrameMetricCompatibility
import P053BoundaryAbelianCartan
import KnotHolonomy.P002I02.OriginalOffAxisDensity

/-! A local extension for the original native connection at any strict
tail axis point. The full smooth frame and its metric compatibility are
produced from S. Applications must supply the actual off-axis frame,
whose fixed-sheet equations have already been derived geometrically. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalNativeParallel
open Geometry Geometry.GG13 Geometry.GG14 Geometry.GG16
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open _root_.P053.ParallelMetricExtension4D
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (c : Completion.Surface d) (a : Model 4)
  (ha : a ∈ actualStrictTail S c) (haxis : normalProjection a = 0)

include hAb ha haxis in
theorem local_parallel_isometry_extension
    (V : Set (Model 4)) (hV : IsOpen V) (haV : a ∈ V)
    (hVU : V ⊆ uniformizingSource S.completion n (S.atlas.charts c).chart)
    (G : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (hG : ContDiffOn ℝ ∞ (fun z => (G z).toContinuousLinearEquiv.toContinuousLinearMap)
      (V ∩ OffAxisSource n (S.atlas.charts c).chart))
    (hPG : ∀ b z, z ∈ V ∩ OffAxisSource n (S.atlas.charts c).chart → ∀ v,
      fderiv ℝ (fun y => G y b) z v + actualReferenceCoverCoefficients S hS c z v (G z b) = 0) :
    ∃ r : ℝ, 0 < r ∧ box canonicalSplit a r ⊆ V ∧
    ∃ H : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
      ContDiffOn ℝ ∞ (fun z => (H z).toContinuousLinearEquiv.toContinuousLinearMap)
        (box canonicalSplit a r) ∧
      ContDiffOn ℝ ∞ (fun z => (H z).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (box canonicalSplit a r) ∧
      (∀ z ∈ box canonicalSplit a r, z ∈ OffAxisSource n (S.atlas.charts c).chart → H z = G z) ∧
      (∀ b z, z ∈ box canonicalSplit a r → ∀ v,
        fderiv ℝ (fun y => H y b) z v + actualReferenceCoverCoefficients S hS c z v (H z b) = 0) := by
  let B := fixedNativeBox a (actualFlatMetricRadius S hS hAb c a ha)
  have hB : IsOpen B := fixedNativeBox_isOpen _ _
  have haB : a ∈ B := fixedNativeBox_center _ (actualFlatMetricRadius_pos S hS hAb c a ha)
  have haz : (canonicalSplit a).2 = 0 := (original_normalProjection_eq_zero_iff a).mp haxis
  obtain ⟨r,hr,hsub⟩ := exists_box_inside canonicalSplit (hB.inter hV) a ⟨haB,haV⟩ haz
  let U := box canonicalSplit a r
  have hU : IsOpen U := box_open canonicalSplit a r
  have hUB : U ⊆ B := fun z hz => (hsub hz).1
  have hUV : U ⊆ V := fun z hz => (hsub hz).2
  let F := actualLocalColourField S hS c a
  have hF : ContDiffOn ℝ ∞ F U :=
    ((actualLocalColourField_smooth S hS c a ha.1).mono
      (actualFlatMetricBox_in_metric S hS hAb c a ha)).mono hUB
  let J := fun z (hz : z ∈ U) => actualFlatMetricFrame S hS hAb c a ha z (hUB hz)
  have hJ (z) (hz : z ∈ U) (b : AdjointModel) : J z hz b = F z b := rfl
  have hPF (b : AdjointModel) (z) (hz : z ∈ U) (v : Model 4) :
      fderiv ℝ (fun y => F y b) z v + actualReferenceCoverCoefficients S hS c z v (F z b) = 0 :=
    actualFlatMetricVector_parallel S hS hAb c a ha z (hUB hz) v b
  have hΓ (z) (hz : z ∈ U) (v : Model 4) (b e : AdjointModel) :
      inner ℝ (actualReferenceCoverCoefficients S hS c z v b) e +
        inner ℝ b (actualReferenceCoverCoefficients S hS c z v e) = 0 :=
    _root_.P053.ParallelFrameMetricCompatibility.connection_skew U hU
      (actualReferenceCoverCoefficients S hS c) F hF J hJ hPF z hz v b e
  have hpun : punctured canonicalSplit U ⊆ V ∩ OffAxisSource n (S.atlas.charts c).chart := by
    intro z hz
    refine ⟨hUV hz.1,(originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts c)).mpr
      ⟨hVU (hUV hz.1),?_⟩⟩
    exact fun he => hz.2 ((original_normalProjection_eq_zero_iff z).mp he)
  have hconn := punctured_box_connected canonicalSplit a hr
  obtain ⟨H,hs,hsi,hread,hpar⟩ := parallel_isometry_extension canonicalSplit U hU
    hconn.isConnected.isPreconnected hconn.nonempty (actualReferenceCoverCoefficients S hS c) hΓ
    F hF J hJ hPF G (hG.mono hpun) (fun b z hz => hPG b z (hpun hz))
  refine ⟨r,hr,hUV,H,hs,hsi,?_,hpar⟩
  intro z hz hoff
  apply hread z
  refine ⟨hz,?_⟩
  have hne := originalOffAxis_normalProjection_ne_zero S.bundle (S.atlas.charts c) ⟨z,hoff⟩
  exact fun he => hne ((original_normalProjection_eq_zero_iff z).mpr he)

#print axioms local_parallel_isometry_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OriginalNativeParallel
