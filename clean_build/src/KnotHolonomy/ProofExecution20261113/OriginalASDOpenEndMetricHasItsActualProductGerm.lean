import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame

noncomputable section

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm

universe u

def ExpectedWholeB2344 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let End := UnitS3 × Completion.PositiveTime
    let I := Completion.ambientEndModel
    ∀ (side : Bool) (p : End) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side p hp
      let g := S.metricData.metric
      ∃ (F : End → P) (J : P → End),
        F p = q ∧ J q = p ∧
        ContMDiffAt I (𝓡 4) ∞ F p ∧
        ContMDiffAt (𝓡 4) I ∞ J q ∧
        (J ∘ F) =ᶠ[𝓝 p] id ∧
        (F ∘ J) =ᶠ[𝓝 q] id ∧
        ∀ᶠ x in 𝓝 p,
          ∃ hx : ASDGeometry.openEndMap (d := disk) side x ∉ range (Completion.surfaceMap disk),
            F x = ASDGeometry.endPoint G side x hx ∧ 1 < x.2.val ∧
            (∀ v : TangentSpace I x, mfderiv I (𝓡 4) F x v =
              ASDGeometry.endVector G side x hx v) ∧
            ∀ v w : TangentSpace I x,
              g.tensor (F x) (mfderiv I (𝓡 4) F x v) (mfderiv I (𝓡 4) F x w) =
                v.2 * w.2 + SphereIntegration.patchedConeInner
                  (ASDGeometry.endKnot (K := K) side) (n : ℝ)
                  (ASDGeometry.endBoundaryPoint G side x hx) v.1 w.1

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private openEndEmbedding openEndImmersion smooth_open_immersion_inverse
  complementInclusionInvertible
  from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame

private abbrev EndDomain := UnitS3 × Completion.PositiveTime

private def liftedEnd {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (base : ASDGeometry.Complement G)
    (x : EndDomain) : ASDGeometry.Complement G := by
  classical
  exact if hx : ASDGeometry.openEndMap (d := disk) side x ∉ range (Completion.surfaceMap disk)
    then ASDGeometry.endPoint G side x hx else base

private theorem liftedEnd_eq {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (base : ASDGeometry.Complement G)
    (x : EndDomain)
    (hx : ASDGeometry.openEndMap (d := disk) side x ∉ range (Completion.surfaceMap disk)) :
    liftedEnd G side base x = ASDGeometry.endPoint G side x hx := by
  simp [liftedEnd, hx]

private theorem endComplement_open {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) :
    IsOpen {x : EndDomain |
      ASDGeometry.openEndMap (d := disk) side x ∉ range (Completion.surfaceMap disk)} :=
  G.surfaceClosed.isOpen_compl.preimage (openEndEmbedding G side).continuous

private theorem liftedEnd_ambient_germ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (base : ASDGeometry.Complement G)
    (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ∘ liftedEnd G side base)
      =ᶠ[𝓝 p] ASDGeometry.openEndMap (d := disk) side := by
  filter_upwards [(endComplement_open G side).mem_nhds hp] with x hx
  change (liftedEnd G side base x).val = _
  rw [liftedEnd_eq G side base x hx]
  rfl

private theorem liftedEnd_smooth {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (base : ASDGeometry.Complement G)
    (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ (liftedEnd G side base) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen (liftedEnd G side base) p).mp
  exact ((openEndImmersion G side).isImmersionAt p).contMDiffAt.congr_of_eventuallyEq
    (liftedEnd_ambient_germ G side base p hp)

private theorem liftedEnd_derivative {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (base : ASDGeometry.Complement G)
    (x : EndDomain)
    (hx : ASDGeometry.openEndMap (d := disk) side x ∉ range (Completion.surfaceMap disk))
    (v : TangentSpace Completion.ambientEndModel x) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv Completion.ambientEndModel (𝓡 4) (liftedEnd G side base) x v =
      ASDGeometry.endVector G side x hx v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side x hx
  let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
  have hinc : MDifferentiableAt (𝓡 4) (𝓡 4) inc q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiableAt
      (by simp)
  have hf := (liftedEnd_smooth G side base x hx).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (x := x) (y := q) hinc hf (liftedEnd_eq G side base x hx) v
  rw [(liftedEnd_ambient_germ G side base x hx).mfderiv_eq] at h
  exact ((complementInclusionInvertible G q).inverse_apply_eq.mpr h).symm

theorem the_original_asd_open_end_metric_has_its_actual_product_germ : ExpectedWholeB2344.{u} := by
  intro K disk n omega S hGeom
  dsimp only
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p ht hp
  let q := ASDGeometry.endPoint G side p hp
  let F := liftedEnd G side q
  let f : EndDomain → Completion.Ambient disk := ASDGeometry.openEndMap (d := disk) side
  let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
  have hOpen : Topology.IsOpenEmbedding f := openEndEmbedding G side
  obtain ⟨j, hj, hLeft, hRight⟩ :=
    smooth_open_immersion_inverse f hOpen p ((openEndImmersion G side).isImmersionAt p)
  let J := j ∘ inc
  have hFp : F p = q := liftedEnd_eq G side q p hp
  have hJq : J q = p := hLeft.self_of_nhds
  have hInc : ContMDiff (𝓡 4) (𝓡 4) ∞ inc :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  have hJ : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ J q :=
    hj.comp_of_eq hInc.contMDiffAt (show inc q = f p from rfl)
  have hFinc : (inc ∘ F) =ᶠ[𝓝 p] f := liftedEnd_ambient_germ G side q p hp
  have hLF : (J ∘ F) =ᶠ[𝓝 p] id := by
    filter_upwards [hFinc, hLeft] with x hFx hjx
    change j ((inc ∘ F) x) = x
    rw [hFx]
    exact hjx
  have hRF : (F ∘ J) =ᶠ[𝓝 q] id := by
    have hPull : ∀ᶠ y in 𝓝 q, f (J y) = inc y :=
      (continuous_subtype_val.continuousAt (x := q)).tendsto.eventually hRight
    filter_upwards [hPull] with y hy
    have hySafe : f (J y) ∉ range (Completion.surfaceMap disk) := by
      rw [hy]
      exact y.property
    apply Subtype.ext
    change inc (F (J y)) = inc y
    exact (congrArg inc (liftedEnd_eq G side q (J y) hySafe)).trans hy
  refine ⟨F, J, hFp, hJq, liftedEnd_smooth G side q p hp, hJ, hLF, hRF, ?_⟩
  have hTimeOpen : IsOpen ((fun x : EndDomain => x.2.val) ⁻¹' Ioi (1 : ℝ)) :=
    isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)
  filter_upwards [(endComplement_open G side).mem_nhds hp, hTimeOpen.mem_nhds ht] with x hx htx
  have hFx : F x = ASDGeometry.endPoint G side x hx := liftedEnd_eq G side q x hx
  have hDx (v : TangentSpace Completion.ambientEndModel x) :
      mfderiv Completion.ambientEndModel (𝓡 4) F x v = ASDGeometry.endVector G side x hx v :=
    liftedEnd_derivative G side q x hx v
  refine ⟨hx, hFx, htx, hDx, ?_⟩
  intro v w
  rw [hDx v, hDx w, hFx]
  exact same_original_end_metric_is_the_actual_product_metric S hGeom side x htx hx v w

end KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
