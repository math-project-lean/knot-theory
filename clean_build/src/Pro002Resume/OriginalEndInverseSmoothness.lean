import Pro002Resume.OriginalEndSmoothMap

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndSmoothMap
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalEndInverseSmoothness

variable {K : Representative} {disk : ImmersedDisk K}
  {N EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
  [TopologicalSpace N] [ChartedSpace HN N]

/-- Smoothness is detected by the literal original end inclusion, provided
the parameter map is continuous. This follows from the original completion
immersion and the actual open-subtype chart structures. -/
theorem actual_end_map_detects_smoothness_at
    (G : Completion.Geometry disk) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ∀ (f : N → B × ↥Completion.PositiveTime) (x : N),
      ContinuousAt f x →
      ContMDiffAt IN (𝓡 4) ∞ (actualEndMap G side ∘ f) x →
      ContMDiffAt IN Completion.ambientEndModel ∞ f x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro B f x hf hmap
  let g : N → ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime :=
    fun y => ((f y).1.val,(f y).2)
  have hgcont : ContinuousAt g x :=
    (continuous_subtype_val.continuousAt.comp hf.fst).prodMk hf.snd
  have hImm : IsImmersionAt Completion.ambientEndModel (𝓡 4) ∞
      (ASDGeometry.openEndMap (K := K) (d := disk) side) (g x) := by
    cases side with
    | false => exact G.innerOpenEnd_immersion.isImmersionAt (g x)
    | true => exact G.outerOpenEnd_immersion.isImmersionAt (g x)
  have hInc : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) :=
    contMDiff_subtype_val
  have hComposite : ContMDiffAt IN (𝓡 4) ∞
      (ASDGeometry.openEndMap (K := K) (d := disk) side ∘ g) x := by
    change ContMDiffAt IN (𝓡 4) ∞
      ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ∘
        (actualEndMap G side ∘ f)) x
    exact (hInc (actualEndMap G side (f x))).comp x hmap
  have hg : ContMDiffAt IN Completion.ambientEndModel ∞ g x :=
    (ContMDiffAt.iff_comp_isImmersionAt hImm).mpr ⟨hgcont,hComposite⟩
  have hfirst : ContMDiffAt IN (𝓡 3) ∞ (fun y => (f y).1) x :=
    (ContMDiffAt.subtypeVal_comp_iff
      (KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) side))
      (fun y => (f y).1) x).mp hg.fst
  exact hfirst.prodMk hg.snd

/-- The same continuous actual inverse on an open physical region is
automatically smooth. The inverse equality is the literal one; no chosen
Sobolev inverse or native-return assumption is involved. -/
theorem same_continuous_actual_end_inverse_is_smooth
    (G : Completion.Geometry disk) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ∀ (U : TopologicalSpace.Opens (ASDGeometry.Complement G))
      (r : U → B × ↥Completion.PositiveTime),
      Continuous r →
      (∀ q, actualEndMap G side (r q) = q.val) →
      ContMDiff (𝓡 4) Completion.ambientEndModel ∞ r := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro B U r hr hInv
  have hIncl : ContMDiff (𝓡 4) (𝓡 4) ∞
      (Subtype.val : U → ASDGeometry.Complement G) := contMDiff_subtype_val
  have hComposite : ContMDiff (𝓡 4) (𝓡 4) ∞ (actualEndMap G side ∘ r) :=
    hIncl.congr hInv
  intro q
  exact actual_end_map_detects_smoothness_at (𝓡 4) G side r q hr.continuousAt (hComposite q)

end Pro002Resume.OriginalEndInverseSmoothness
