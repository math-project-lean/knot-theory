import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalMapBundle
import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import KnotHolonomy.ContractRevision20261026.NativeActualOriginalRadialWall
import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget
import KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood
import KnotHolonomy.ContractRevision20261026.NativeBoundarylessChartSmoothInverse

/-!
Exact five-body assembly of the actual same-F_L end inverse-function,
original inverse-branch gluing, actual prescribed-core closed embedding,
noncompact injective shrinking, and actual smooth inverse construction.
Each original post-import body and namespace is preserved byte for byte.
This is ONE fresh owner candidate with 56 public roots, not five qualified
components. No wrapper aliases or old standalone olean files are produced.
Actual source, all generated-owned declarations, same-source bytes and
external restoration remain subject to unchanged real validation gates.
-/

/- Frozen original body 01: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction -/
section

/-!
Full derivative and local inverse of the SAME actual relative-lift normal map
at every original open-radius end parameter, for the WHOLE original EndTime,
including time zero. The actual whole-seam quotient parameter P is smooth in
the original normal total-space topology, and the already proved actual end
agreement identifies F_L composed with P with the original whole tube H on
the original open tube times the nonnegative seam halfspace.

That literal halfspace has a unique manifold differential even at time zero.
Consequently the FULL derivatives agree there; no positive-time-only limit
or assumed end derivative is substituted. The actual inverse-tube derivative
makes D F_L surjective. Both original tangent models have dimension four, so
the actual D F_L is bijective and has a continuous linear inverse. The point
transport in the derivative identity is only between the two already proved
equal original values F_L(P(z)) and H(z).

The existing qualified IFT then supplies an open local-homeomorphism region
in the exact same D_L containing every original zero and BOTH full prescribed
original end images. Injectivity on one neighborhood retaining this union
still requires the actual relative closed-embedding/glued-inverse argument;
it is not concluded here. No radius, time, side, norm, or point is replaced.
Candidate source: no native execution, strict qualification, or adoption is
claimed by the existence of this file.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection
open KnotHolonomy.ContractRevision20261025.NativeActualNormalMapDifferential
open KnotHolonomy.ContractRevision20261025.NativeBoundarylessChartInverseFunction
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualNormalEndParameterRegularity

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.originalNonnegativeSeamTimes,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.originalNonnegativeSeamTimes_uniqueMDiffWithinAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.originalEndParameterRegion,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.originalEndParameterRegion_uniqueMDiffWithinAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.wholeSeamQuotientParameter_originalRegion,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.relativeLiftNormalMap_end_composite_mfderiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.relativeLiftNormalMap_end_mfderiv_surjective,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.relativeLiftNormalMap_end_mfderiv_bijective,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.relativeLiftNormalMap_end_mfderiv_isInvertible,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.relativeLiftNormalMap_originalEnd_mfderiv_isInvertible,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.actualOriginalNormalEndImage,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.actualOriginalNormalEndImage_subset_domain,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.actualZeroAndOriginalNormalEnds,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction.relativeLiftNormalMap_exists_open_localHomeomorph_all_originalEnds
  ] do
    if env.contains name then
      throwError "Actual original-end inverse-function declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction

variable {K : Representative} {d : ImmersedDisk K}

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))

/-- The original nonnegative time region, inside the original open seam. -/
def originalNonnegativeSeamTimes (d : ImmersedDisk K) : Set (SeamTime d) :=
  {t | 0 ≤ (t : ℝ)}

/-- The original halfspace has a unique differential at ALL its points,
including its zero boundary. The only change of coordinates is the actual
smooth inclusion of the original open SeamTime subtype and its local inverse. -/
theorem originalNonnegativeSeamTimes_uniqueMDiffWithinAt (d : ImmersedDisk K)
    (t : SeamTime d) (ht : t ∈ originalNonnegativeSeamTimes d) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (originalNonnegativeSeamTimes d) t := by
  let e : OpenPartialHomeomorph (SeamTime d) ℝ :=
    (seamTimeOpen d).openPartialHomeomorphSubtypeCoe ⟨t⟩
  have he : e.MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) := by
    constructor
    · intro u hu
      change MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (Subtype.val : SeamTime d → ℝ) e.source u
      exact ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ))
        (n := ∞) (U := seamTimeOpen d)).contMDiffAt.mdifferentiableAt
          (by simp)).mdifferentiableWithinAt
    · intro u hu
      have hval : (Subtype.val ∘ e.symm) =ᶠ[𝓝 u] (id : ℝ → ℝ) := by
        filter_upwards [e.open_target.mem_nhds hu] with v hv
        exact e.right_inv hv
      have hvalSmooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (Subtype.val ∘ e.symm) u :=
        contMDiffAt_id.congr_of_eventuallyEq hval
      have hsymmSmooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ e.symm u :=
        (ContMDiffAt.subtypeVal_comp_iff (seamTimeOpen d) e.symm u).mp hvalSmooth
      exact (hsymmSmooth.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hreal : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Ici (0 : ℝ)) (t : ℝ) :=
    (uniqueDiffOn_Ici (0 : ℝ) (t : ℝ) ht).uniqueMDiffWithinAt
  have htarget : (t : ℝ) ∈ e.target := by
    simp only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    change -globalCollarWidth d < (t : ℝ)
    have ht' := t.property
    change -globalCollarWidth d < (t : ℝ) at ht'
    exact ht'
  have hpre := hreal.preimage_openPartialHomeomorph he.symm htarget
  have hpoint : e.symm (t : ℝ) = t := e.left_inv (by simp only [e,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source, mem_univ])
  have hset : e.symm.target ∩ e.symm.symm ⁻¹' Ici (0 : ℝ) =
      originalNonnegativeSeamTimes d := by
    ext u
    change (u ∈ e.source ∧ 0 ≤ (u : ℝ)) ↔ 0 ≤ (u : ℝ)
    rw [show e.source = univ from rfl]
    simp only [mem_univ, true_and]
  rw [hset, hpoint] at hpre
  exact hpre

/-- The ORIGINAL open radius times the WHOLE original nonnegative seam.
No smaller radius and no strictly positive replacement of time is used. -/
def originalEndParameterRegion (d : ImmersedDisk K) (side : Bool) :
    Set (Source × SeamTime d) :=
  (tubeDomainOpen (endKnot (K := K) side) : Set Source) ×ˢ originalNonnegativeSeamTimes d

theorem originalEndParameterRegion_uniqueMDiffWithinAt (d : ImmersedDisk K)
    (side : Bool) (z : Source × SeamTime d) (hz : z ∈ originalEndParameterRegion d side) :
    UniqueMDiffWithinAt wholeSeamTubeModel (originalEndParameterRegion d side) z := by
  exact ((tubeDomainOpen (endKnot (K := K) side)).isOpen.uniqueMDiffWithinAt
    (I := sourceModel) hz.1).prod
      (originalNonnegativeSeamTimes_uniqueMDiffWithinAt d z.2 hz.2)

/-- True-domain membership and the SAME actual map's literal original tube
value on the original halfspace. Both assertions are already supplied by
the actual end-flow agreement after the proved equality of the parameters. -/
theorem wholeSeamQuotientParameter_originalRegion (G : Geometry d) (side : Bool)
    (z : Source × SeamTime d) (hz : z ∈ originalEndParameterRegion d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    wholeSeamQuotientParameter G side z ∈ relativeLiftNormalDomain G ∧
      relativeLiftNormalMap G (wholeSeamQuotientParameter G side z) =
        wholeSeamTubeMap d side z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rcases z with ⟨⟨c, v⟩, τ⟩
  let t : EndTime := ⟨(τ : ℝ), hz.2⟩
  have ht : seamTimeOfEndTime d t = τ := Subtype.ext rfl
  have hv : ‖v‖ < tubeRadius (endKnot (K := K) side) := hz.1
  have hactual := relativeLiftNormalMap_originalEnd G side c t v hv
  have hp : wholeSeamQuotientParameter G side ((c, v), τ) =
      originalEndQuotientParameter G side c t v := by
    simpa only [ht] using wholeSeamQuotientParameter_originalEnd G side c t v
  have hH : wholeSeamTubeMap d side ((c, v), τ) =
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
    rw [← ht, wholeSeamTube_nonnegative_time]
  constructor
  · rw [hp]
    exact hactual.1
  · rw [hp, hH]
    exact hactual.2

/-- The FULL derivative identity at every original halfspace point, in
particular at t = 0. The target transport is between the actual equal values
proved by wholeSeamQuotientParameter_originalRegion, not arbitrary points. -/
theorem relativeLiftNormalMap_end_composite_mfderiv (G : Geometry d) (side : Bool)
    (z : Source × SeamTime d) (hz : z ∈ originalEndParameterRegion d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (mfderiv IN (𝓡 4) (relativeLiftNormalMap G) (wholeSeamQuotientParameter G side z)).comp
      (mfderiv wholeSeamTubeModel IN (wholeSeamQuotientParameter G side) z) =
      (tangentSpaceCast (𝓡 4) (wholeSeamTubeMap d side z)
        (relativeLiftNormalMap G (wholeSeamQuotientParameter G side z))).toContinuousLinearMap.comp
          (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side) z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let F := relativeLiftNormalMap G
  let P := wholeSeamQuotientParameter G side
  let H := wholeSeamTubeMap d side
  have hactual := wholeSeamQuotientParameter_originalRegion G side z hz
  have hF : MDifferentiableAt IN (𝓡 4) F (P z) :=
    ((relativeLiftNormalMap_contMDiffOn G).contMDiffAt
      ((relativeLiftNormalDomain_isOpen G).mem_nhds hactual.1)).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt wholeSeamTubeModel IN P z :=
    (wholeSeamQuotientParameter_contMDiff G side).contMDiffAt.mdifferentiableAt (by simp)
  have hH : MDifferentiableAt wholeSeamTubeModel (𝓡 4) H z :=
    (wholeSeamTubeMap_contMDiff G side).contMDiffAt.mdifferentiableAt (by simp)
  have hFP : MDifferentiableAt wholeSeamTubeModel (𝓡 4) (F ∘ P) z := hF.comp z hP
  have hunique := originalEndParameterRegion_uniqueMDiffWithinAt d side z hz
  have he : ∀ w ∈ originalEndParameterRegion d side, (F ∘ P) w = H w :=
    fun w hw => (wholeSeamQuotientParameter_originalRegion G side w hw).2
  have hd := mfderivWithin_congr_of_mem (I := wholeSeamTubeModel) (I' := 𝓡 4)
    (s := originalEndParameterRegion d side) he hz
  rw [mfderivWithin_eq_mfderiv hunique hFP,
    mfderivWithin_eq_mfderiv hunique hH, mfderiv_comp z hF hP] at hd
  exact hd

/-- Surjectivity is forced by the actual inverse-tube derivative. It is not
an input about the normal lift or its whole-seam parameter. -/
theorem relativeLiftNormalMap_end_mfderiv_surjective (G : Geometry d) (side : Bool)
    (z : Source × SeamTime d) (hz : z ∈ originalEndParameterRegion d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Surjective (mfderiv IN (𝓡 4) (relativeLiftNormalMap G)
      (wholeSeamQuotientParameter G side z)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let F := relativeLiftNormalMap G
  let P := wholeSeamQuotientParameter G side
  let H := wholeSeamTubeMap d side
  have hpoint : F (P z) = H z :=
    (wholeSeamQuotientParameter_originalRegion G side z hz).2
  let C : TangentSpace (𝓡 4) (H z) ≃L[ℝ] TangentSpace (𝓡 4) (F (P z)) :=
    tangentSpaceCast (𝓡 4) (H z) (F (P z))
  have hext : z.1 ∈ extendedDomainOpen (endKnot (K := K) side) := by
    change ‖z.1.2‖ < extendedRadius (endKnot (K := K) side)
    exact lt_trans hz.1 (tubeRadius_lt_extendedRadius _)
  have hH := (wholeSeamTube_mfderiv_bijective G side z hext).2
  have hd := relativeLiftNormalMap_end_composite_mfderiv G side z hz
  intro w
  obtain ⟨v, hv⟩ := hH (C.symm w)
  refine ⟨mfderiv wholeSeamTubeModel IN P z v, ?_⟩
  have happ := congrArg
    (fun A : TangentSpace wholeSeamTubeModel z →L[ℝ]
      TangentSpace (𝓡 4) (F (P z)) => A v) hd
  change mfderiv IN (𝓡 4) F (P z) (mfderiv wholeSeamTubeModel IN P z v) =
    C (mfderiv wholeSeamTubeModel (𝓡 4) H z v) at happ
  rw [hv, C.apply_symm_apply] at happ
  exact happ

/-- The dimensions are those of the existing original tangent models
(two surface plus two normal dimensions, versus four ambient dimensions).
The preferred chart equivalences here are used only to compute these ranks. -/
theorem relativeLiftNormalMap_end_mfderiv_bijective (G : Geometry d) (side : Bool)
    (z : Source × SeamTime d) (hz : z ∈ originalEndParameterRegion d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Bijective (mfderiv IN (𝓡 4) (relativeLiftNormalMap G)
      (wholeSeamQuotientParameter G side z)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let q := wholeSeamQuotientParameter G side z
  let F := relativeLiftNormalMap G
  let D := mfderiv IN (𝓡 4) F q
  have hs : Surjective D := relativeLiftNormalMap_end_mfderiv_surjective G side z hz
  have hdim : Module.finrank ℝ (TangentSpace IN q) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (F q)) := by
    calc
      Module.finrank ℝ (TangentSpace IN q) = Module.finrank ℝ (Model 2 × Model 2) :=
        (preferredChartEquiv IN q).toLinearEquiv.finrank_eq
      _ = Module.finrank ℝ (Model 4) := by simp [Model, Module.finrank_prod]
      _ = Module.finrank ℝ (TangentSpace (𝓡 4) (F q)) :=
        (preferredChartEquiv (𝓡 4) (F q)).toLinearEquiv.finrank_eq.symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := D.toLinearMap)).mpr hs, hs⟩

/-- The continuous inverse belongs to the actual full derivative. No new
normed-space structure is installed on either original tangent space. -/
theorem relativeLiftNormalMap_end_mfderiv_isInvertible (G : Geometry d) (side : Bool)
    (z : Source × SeamTime d) (hz : z ∈ originalEndParameterRegion d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (mfderiv IN (𝓡 4) (relativeLiftNormalMap G)
      (wholeSeamQuotientParameter G side z)).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let D := mfderiv IN (𝓡 4) (relativeLiftNormalMap G) (wholeSeamQuotientParameter G side z)
  let e := LinearEquiv.ofBijective D.toLinearMap
    (relativeLiftNormalMap_end_mfderiv_bijective G side z hz)
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

/-- The literal frozen original quotient parameter has an invertible FULL
derivative for every original EndTime, including zero, on the full original
open radius. Only the actual equality to the whole-seam parameter is used. -/
theorem relativeLiftNormalMap_originalEnd_mfderiv_isInvertible (G : Geometry d)
    (side : Bool) (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (mfderiv IN (𝓡 4) (relativeLiftNormalMap G)
      (originalEndQuotientParameter G side c t v)).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let z : Source × SeamTime d := ((c, v), seamTimeOfEndTime d t)
  have hz : z ∈ originalEndParameterRegion d side := ⟨hv, t.property⟩
  have h := relativeLiftNormalMap_end_mfderiv_isInvertible G side z hz
  change (mfderiv IN (𝓡 4) (relativeLiftNormalMap G)
    (wholeSeamQuotientParameter G side ((c, v), seamTimeOfEndTime d t))).IsInvertible at h
  rw [wholeSeamQuotientParameter_originalEnd G side c t v] at h
  exact h

/-- The exact original normal end image, using the literal original vector
condition and every original nonnegative time. This is not a quotient-metric
ball and is not restricted to a newly chosen smaller radius. -/
def actualOriginalNormalEndImage (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Set (ActualNormalTotalSpace G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact range (fun z : {p : Source // ‖p.2‖ < tubeRadius (endKnot (K := K) side)} × EndTime =>
    originalEndQuotientParameter G side z.1.val.1 z.2 z.1.val.2)

theorem actualOriginalNormalEndImage_subset_domain (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualOriginalNormalEndImage G side ⊆ relativeLiftNormalDomain G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rintro q ⟨⟨p, t⟩, rfl⟩
  exact (relativeLiftNormalMap_originalEnd G side p.val.1 t p.val.2 p.property).1

/-- The entire prescribed union that the relative shrinking must preserve. -/
def actualZeroAndOriginalNormalEnds (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Set (ActualNormalTotalSpace G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact actualNormalZeroImage G ∪
    (actualOriginalNormalEndImage G false ∪ actualOriginalNormalEndImage G true)

/-- The existing qualified IFT now applies to the SAME actual map on its
SAME exact domain at every point of the prescribed union, with G as the only
geometric input. Every original zero and both complete original open-radius
end images, including their time-zero sections, lie in the resulting region.
Global injectivity still requires the separate actual inverse-gluing proof. -/
theorem relativeLiftNormalMap_exists_open_localHomeomorph_all_originalEnds
    (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ W : Set (ActualNormalTotalSpace G),
      IsOpen W ∧ actualZeroAndOriginalNormalEnds G ⊆ W ∧ W ⊆ relativeLiftNormalDomain G ∧
      IsLocalHomeomorphOn (relativeLiftNormalMap G) W := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  refine exists_open_localHomeomorph_neighborhood_of_contMDiffOn IN (𝓡 4)
    (actualZeroAndOriginalNormalEnds G) (relativeLiftNormalDomain G)
    (relativeLiftNormalDomain_isOpen G) ?_
    (relativeLiftNormalMap_contMDiffOn G) ?_
  · intro q hq
    change q ∈ actualNormalZeroImage G ∪
      (actualOriginalNormalEndImage G false ∪ actualOriginalNormalEndImage G true) at hq
    rcases hq with hzero | (hfalse | htrue)
    · rcases hzero with ⟨p, rfl⟩
      exact relativeLiftNormalDomain_zero_mem G p
    · exact actualOriginalNormalEndImage_subset_domain G false hfalse
    · exact actualOriginalNormalEndImage_subset_domain G true htrue
  · intro q hq
    change q ∈ actualNormalZeroImage G ∪
      (actualOriginalNormalEndImage G false ∪ actualOriginalNormalEndImage G true) at hq
    rcases hq with hzero | (hfalse | htrue)
    · rcases hzero with ⟨p, rfl⟩
      exact relativeLiftNormalMap_zero_mfderiv_isInvertible G p
    · rcases hfalse with ⟨⟨p, t⟩, rfl⟩
      exact relativeLiftNormalMap_originalEnd_mfderiv_isInvertible G false
        p.val.1 t p.val.2 p.property
    · rcases htrue with ⟨⟨p, t⟩, rfl⟩
      exact relativeLiftNormalMap_originalEnd_mfderiv_isInvertible G true
        p.val.1 t p.val.2 p.property

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction
end

end

/- Frozen original body 02: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches -/
section

/-!
The three concrete inverse branches needed to preserve the entire original
zero image and both original open-radius ends for the SAME actual F_L.

On the original surface image, use the inverse of the original surface
embedding and then the original quotient zero section. On either original
end, use the actual smooth whole-seam parameter P after the actual original
tube inverse H.symm. Its continuity comes from their joint total-space
regularity on the actual H target; no new choice of EndTime is needed.

The original tube source identity proves exact recovery of the literal
originalEndQuotientParameter. The actual end agreement proves the other
inverse identity. On an end/surface overlap, the full original surface
preimage theorem forces the original normal vector to be zero, and the
original surface embedding identifies the SAME original base point.

These are actual G-only branches and identities. Pasting them, proving the
enlarged closed embedding in the original radial-wall complement, and the
relative injective shrinking remain subsequent steps. Candidate source;
no native execution, strict qualification, or adoption is asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualNormalEndParameterRegularity
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalRadialWall

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualSurfaceZeroInverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualSurfaceZeroInverse_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualSurfaceZeroInverse_surfaceMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualSurfaceZeroInverse_mem_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualSurfaceZeroInverse_map_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualOriginalEndInverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualOriginalEndInverse_continuousOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualOriginalEndInverse_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualOriginalEndInverse_mem_end,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualOriginalEndInverse_map_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualOriginalEndInverse_left_inverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualOriginalEndInverse_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches.actualOriginalEndInverse_eq_surfaceInverse
  ] do
    if env.contains name then
      throwError "Actual relative-normal inverse-branch declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches

variable {K : Representative} {d : ImmersedDisk K}

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- Invert the literal original surface embedding on its actual image, then
take the zero of the SAME actual original quotient bundle. -/
def actualSurfaceZeroInverse (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    range (surfaceMap d) → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact zeroSection (Model 2) (ActualNormalQuotient G) ∘
    G.surfaceEmbedding.isEmbedding.toHomeomorph.symm

theorem actualSurfaceZeroInverse_continuous (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    Continuous (actualSurfaceZeroInverse G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  exact (actualNormalZeroSection_continuous G).comp
    G.surfaceEmbedding.isEmbedding.toHomeomorph.symm.continuous

theorem actualSurfaceZeroInverse_surfaceMap (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualSurfaceZeroInverse G ⟨surfaceMap d p, ⟨p, rfl⟩⟩ =
      zeroSection (Model 2) (ActualNormalQuotient G) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change zeroSection (Model 2) (ActualNormalQuotient G)
    (G.surfaceEmbedding.isEmbedding.toHomeomorph.symm ⟨surfaceMap d p, ⟨p, rfl⟩⟩) = _
  rw [Topology.IsEmbedding.toHomeomorph_symm_apply]

theorem actualSurfaceZeroInverse_mem_zero (G : Geometry d) (x : range (surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualSurfaceZeroInverse G x ∈ actualNormalZeroImage G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact ⟨G.surfaceEmbedding.isEmbedding.toHomeomorph.symm x, rfl⟩

theorem actualSurfaceZeroInverse_map_eq (G : Geometry d) (x : range (surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    relativeLiftNormalMap G (actualSurfaceZeroInverse G x) = x.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let e := G.surfaceEmbedding.isEmbedding.toHomeomorph
  change relativeLiftNormalMap G
    (zeroSection (Model 2) (ActualNormalQuotient G) (e.symm x)) = x.val
  rw [relativeLiftNormalMap_zero]
  exact congrArg (Subtype.val : range (surfaceMap d) → Ambient d) (e.apply_symm_apply x)

/-- Literal original whole-seam quotient parameter after the actual original
tube inverse. Only its proven target restrictions are given inverse meaning. -/
def actualOriginalEndInverse (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Ambient d → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact wholeSeamQuotientParameter G side ∘ (wholeSeamTubeHomeomorph G side).symm

/-- Joint continuity holds even on the original closed end tube, because
that actual region is contained in the already proved whole-tube target.
This does not assert time-one flow existence on the radial wall. -/
theorem actualOriginalEndInverse_continuousOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    ContinuousOn (actualOriginalEndInverse G side) (actualClosedEndTube d side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (wholeSeamQuotientParameter_contMDiff G side).continuous.comp_continuousOn
    ((wholeSeamTubeHomeomorph G side).continuousOn_symm.mono
      (wholeSeamTube_closed_end_subset_target G side))

/-- The actual tube inverse recovers the SAME literal original parameter
at every original open-radius vector and every original EndTime, including zero. -/
theorem actualOriginalEndInverse_originalEnd (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualOriginalEndInverse G side
      (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) =
        originalEndQuotientParameter G side c t v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let H := wholeSeamTubeHomeomorph G side
  let z : Source × SeamTime d := ((c, v), seamTimeOfEndTime d t)
  have hz : z ∈ H.source := by
    rw [wholeSeamTubeHomeomorph_source]
    refine ⟨?_, mem_univ _⟩
    change ‖v‖ < extendedRadius (endKnot (K := K) side)
    exact lt_trans hv (tubeRadius_lt_extendedRadius _)
  have he : H z =
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
    change wholeSeamTubeMap d side ((c, v), seamTimeOfEndTime d t) = _
    exact wholeSeamTube_nonnegative_time d side (c, v) t
  change wholeSeamQuotientParameter G side (H.symm _) = _
  rw [← he, H.left_inv hz]
  exact wholeSeamQuotientParameter_originalEnd G side c t v

theorem actualOriginalEndInverse_mem_end (G : Geometry d) (side : Bool)
    (x : Ambient d) (hx : x ∈ actualOriginalOpenEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualOriginalEndInverse G side x ∈ actualOriginalNormalEndImage G side := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rcases hx with ⟨⟨p, t⟩, rfl⟩
  rw [actualOriginalEndInverse_originalEnd G side p.val.1 t p.val.2 p.property]
  exact ⟨(p, t), rfl⟩

theorem actualOriginalEndInverse_map_eq (G : Geometry d) (side : Bool)
    (x : Ambient d) (hx : x ∈ actualOriginalOpenEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    relativeLiftNormalMap G (actualOriginalEndInverse G side x) = x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rcases hx with ⟨⟨p, t⟩, rfl⟩
  rw [actualOriginalEndInverse_originalEnd G side p.val.1 t p.val.2 p.property]
  exact (relativeLiftNormalMap_originalEnd G side p.val.1 t p.val.2 p.property).2

/-- The second inverse identity is proved as well: it is not inferred from
the section identity. The literal original parameter is recovered unchanged. -/
theorem actualOriginalEndInverse_left_inverse (G : Geometry d) (side : Bool)
    (q : ActualNormalTotalSpace G) (hq : q ∈ actualOriginalNormalEndImage G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualOriginalEndInverse G side (relativeLiftNormalMap G q) = q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rcases hq with ⟨⟨p, t⟩, rfl⟩
  rw [(relativeLiftNormalMap_originalEnd G side p.val.1 t p.val.2 p.property).2]
  exact actualOriginalEndInverse_originalEnd G side p.val.1 t p.val.2 p.property

/-- On the entire original surface/end overlap, the original full surface
preimage theorem forces the normal vector to be zero. The base equality is
then reflected by the original surface embedding, not chosen afresh. -/
theorem actualOriginalEndInverse_surface (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ actualOriginalOpenEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualOriginalEndInverse G side (surfaceMap d p) =
      zeroSection (Model 2) (ActualNormalQuotient G) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rcases hp with ⟨⟨q, t⟩, he⟩
  rcases q with ⟨⟨c, v⟩, hv⟩
  have hext : (c, v) ∈ extendedDomainOpen (endKnot (K := K) side) :=
    lt_trans hv (tubeRadius_lt_extendedRadius _)
  have hsurf : wholeSeamTubeMap d side ((c, v), seamTimeOfEndTime d t) ∈
      range (surfaceMap d) := by
    rw [wholeSeamTube_nonnegative_time]
    exact ⟨p, he.symm⟩
  have hvzero : v = 0 :=
    (wholeSeamTube_surface_iff G side ((c, v), seamTimeOfEndTime d t) hext).mp hsurf
  have hbase : originalEndSurfacePoint d side c t = p := by
    apply G.surfaceEmbedding.isEmbedding.injective
    rw [originalEndSurfacePoint_surfaceMap]
    simpa only [hvzero, tubeMap_zero] using he
  rw [← he, actualOriginalEndInverse_originalEnd G side c t v hv,
    hvzero, originalEndQuotientParameter_zero, hbase]

theorem actualOriginalEndInverse_eq_surfaceInverse (G : Geometry d) (side : Bool)
    (x : range (surfaceMap d)) (hx : x.val ∈ actualOriginalOpenEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualOriginalEndInverse G side x.val = actualSurfaceZeroInverse G x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rcases x with ⟨x, hxsurf⟩
  rcases hxsurf with ⟨p, rfl⟩
  rw [actualSurfaceZeroInverse_surfaceMap]
  exact actualOriginalEndInverse_surface G side p hx

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches
end

end

/- Frozen original body 03: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore -/
section

/-!
An actual homeomorphism from the ENTIRE prescribed original normal parameter
union Z union E_false union E_true onto the literal original surface/end core
in the ORIGINAL radial-wall complement. Its forward map is the SAME F_L.

The inverse is concretely defined from the original surface zero inverse and
the actual two branches P_side composed with H_side.symm. Their exact overlap
identities are already proved. Each target piece is closed in the original
wall complement; finite closed-set pasting proves continuity of this actual
inverse. Both inverse identities are proved separately. Neither continuity,
injectivity, an inverse, nor closedness of the desired normal restriction is
an added assumption.

The closed target inclusion then gives the actual closed embedding needed
for relative shrinking. No global closedness of the open-radius normal end
image or of the prescribed union in the unrestricted normal space is used.
Original circle, normal vector radius, both sides, the entire surface and
all original EndTime, including zero, remain fixed. Candidate source; native
execution, strict qualification, restoration and adoption remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalRadialWall
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalInverseBranches
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.prescribedNormals_subset_domain,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.prescribedNormals_map_mem_originalImage,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.prescribedNormals_map_mem_wallComplement,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualPrescribedCoreMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualPrescribedCoreMap_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualRelativeCoreInverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualRelativeCoreInverse_eq_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualRelativeCoreInverse_eq_end,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualRelativeCoreInverse_mem_prescribed,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualRelativeCoreInverse_map_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualRelativeCoreInverse_left_inverse,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualRelativeCoreInverse_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualPrescribedCoreHomeomorph,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore.actualPrescribedCoreMap_isClosedEmbedding
  ] do
    if env.contains name then
      throwError "Actual enlarged relative-normal closed-core declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore

variable {K : Representative} {d : ImmersedDisk K}

theorem prescribedNormals_subset_domain (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualZeroAndOriginalNormalEnds G ⊆ relativeLiftNormalDomain G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q hq
  change q ∈ actualNormalZeroImage G ∪
    (actualOriginalNormalEndImage G false ∪ actualOriginalNormalEndImage G true) at hq
  rcases hq with hz | (hf | ht)
  · rcases hz with ⟨p, rfl⟩
    exact relativeLiftNormalDomain_zero_mem G p
  · exact actualOriginalNormalEndImage_subset_domain G false hf
  · exact actualOriginalNormalEndImage_subset_domain G true ht

/-- The actual image is in the unchanged original surface/open-end union. -/
theorem prescribedNormals_map_mem_originalImage (G : Geometry d)
    (q : ActualNormalTotalSpace G) (hq : q ∈ actualZeroAndOriginalNormalEnds G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    relativeLiftNormalMap G q ∈ range (surfaceMap d) ∪
      (actualOriginalOpenEndTube d false ∪ actualOriginalOpenEndTube d true) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change q ∈ actualNormalZeroImage G ∪
    (actualOriginalNormalEndImage G false ∪ actualOriginalNormalEndImage G true) at hq
  rcases hq with hz | (hf | ht)
  · rcases hz with ⟨p, rfl⟩
    rw [relativeLiftNormalMap_zero]
    exact Or.inl ⟨p, rfl⟩
  · rcases hf with ⟨⟨p, t⟩, rfl⟩
    rw [(relativeLiftNormalMap_originalEnd G false p.val.1 t p.val.2 p.property).2]
    exact Or.inr (Or.inl ⟨(p, t), rfl⟩)
  · rcases ht with ⟨⟨p, t⟩, rfl⟩
    rw [(relativeLiftNormalMap_originalEnd G true p.val.1 t p.val.2 p.property).2]
    exact Or.inr (Or.inr ⟨(p, t), rfl⟩)

theorem prescribedNormals_map_mem_wallComplement (G : Geometry d)
    (q : ActualNormalTotalSpace G) (hq : q ∈ actualZeroAndOriginalNormalEnds G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    relativeLiftNormalMap G q ∈ originalWallComplement d := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rcases prescribedNormals_map_mem_originalImage G q hq with hs | (hf | ht)
  · exact originalSurface_subset_wallComplement G hs
  · exact originalOpenEnd_subset_wallComplement G false hf
  · exact originalOpenEnd_subset_wallComplement G true ht

/-- The forward map is literally F_L, with only proven subtype memberships. -/
def actualPrescribedCoreMap (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualZeroAndOriginalNormalEnds G → originalRelativeTargetCore d := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => ⟨⟨relativeLiftNormalMap G q.val,
    prescribedNormals_map_mem_wallComplement G q.val q.property⟩,
      prescribedNormals_map_mem_originalImage G q.val q.property⟩

theorem actualPrescribedCoreMap_continuous (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    Continuous (actualPrescribedCoreMap G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hF : Continuous
      ((actualZeroAndOriginalNormalEnds G).domRestrict (relativeLiftNormalMap G)) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((relativeLiftNormalMap_contMDiffOn G).continuousOn.mono
        (prescribedNormals_subset_domain G))
  have hC : Continuous (fun q : actualZeroAndOriginalNormalEnds G =>
      (actualPrescribedCoreMap G q).val) := hF.subtype_mk _
  exact hC.subtype_mk _

/-- Actual finite-piece inverse. Surface priority is harmless precisely
because the original end/surface overlap equality was proved beforehand. -/
def actualRelativeCoreInverse (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    originalRelativeTargetCore d → ActualNormalTotalSpace G := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun x =>
    if hs : x.val.val ∈ range (surfaceMap d) then
      actualSurfaceZeroInverse G ⟨x.val.val, hs⟩
    else if x.val.val ∈ actualOriginalOpenEndTube d false then
      actualOriginalEndInverse G false x.val.val
    else actualOriginalEndInverse G true x.val.val

theorem actualRelativeCoreInverse_eq_surface (G : Geometry d)
    (x : originalRelativeTargetCore d) (hx : x.val.val ∈ range (surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeCoreInverse G x = actualSurfaceZeroInverse G ⟨x.val.val, hx⟩ := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  simp only [actualRelativeCoreInverse, dif_pos hx]

theorem actualRelativeCoreInverse_eq_end (G : Geometry d) (side : Bool)
    (x : originalRelativeTargetCore d) (hx : x.val.val ∈ actualOriginalOpenEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeCoreInverse G x = actualOriginalEndInverse G side x.val.val := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  by_cases hs : x.val.val ∈ range (surfaceMap d)
  · exact (actualRelativeCoreInverse_eq_surface G x hs).trans
      (actualOriginalEndInverse_eq_surfaceInverse G side ⟨x.val.val, hs⟩ hx).symm
  · cases side with
    | false =>
        simp only [actualRelativeCoreInverse, dif_neg hs, if_pos hx]
    | true =>
        have hf : x.val.val ∉ actualOriginalOpenEndTube d false := by
          intro hf
          have hf' : x.val ∈ originalRelativeEndBranch d false := hf
          have ht' : x.val ∈ originalRelativeEndBranch d true := hx
          exact Set.disjoint_left.mp (originalRelativeEndBranches_disjoint G) hf' ht'
        simp only [actualRelativeCoreInverse, dif_neg hs, if_neg hf]

theorem actualRelativeCoreInverse_mem_prescribed (G : Geometry d)
    (x : originalRelativeTargetCore d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeCoreInverse G x ∈ actualZeroAndOriginalNormalEnds G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hx : x.val.val ∈ range (surfaceMap d) ∪
      (actualOriginalOpenEndTube d false ∪ actualOriginalOpenEndTube d true) := x.property
  change actualRelativeCoreInverse G x ∈ actualNormalZeroImage G ∪
    (actualOriginalNormalEndImage G false ∪ actualOriginalNormalEndImage G true)
  rcases hx with hs | (hf | ht)
  · rw [actualRelativeCoreInverse_eq_surface G x hs]
    exact Or.inl (actualSurfaceZeroInverse_mem_zero G ⟨x.val.val, hs⟩)
  · rw [actualRelativeCoreInverse_eq_end G false x hf]
    exact Or.inr (Or.inl (actualOriginalEndInverse_mem_end G false x.val.val hf))
  · rw [actualRelativeCoreInverse_eq_end G true x ht]
    exact Or.inr (Or.inr (actualOriginalEndInverse_mem_end G true x.val.val ht))

/-- The actual forward-after-inverse identity on the complete target core. -/
theorem actualRelativeCoreInverse_map_eq (G : Geometry d)
    (x : originalRelativeTargetCore d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    relativeLiftNormalMap G (actualRelativeCoreInverse G x) = x.val.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hx : x.val.val ∈ range (surfaceMap d) ∪
      (actualOriginalOpenEndTube d false ∪ actualOriginalOpenEndTube d true) := x.property
  rcases hx with hs | (hf | ht)
  · rw [actualRelativeCoreInverse_eq_surface G x hs]
    exact actualSurfaceZeroInverse_map_eq G ⟨x.val.val, hs⟩
  · rw [actualRelativeCoreInverse_eq_end G false x hf]
    exact actualOriginalEndInverse_map_eq G false x.val.val hf
  · rw [actualRelativeCoreInverse_eq_end G true x ht]
    exact actualOriginalEndInverse_map_eq G true x.val.val ht

/-- The inverse-after-forward identity is independently proved on every
point of Z union E_false union E_true; a section alone is never used to
infer injectivity. The values are the literal original normal parameters. -/
theorem actualRelativeCoreInverse_left_inverse (G : Geometry d)
    (q : actualZeroAndOriginalNormalEnds G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeCoreInverse G (actualPrescribedCoreMap G q) = q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let x := actualPrescribedCoreMap G q
  have hval : x.val.val = relativeLiftNormalMap G q.val := rfl
  change actualRelativeCoreInverse G x = q.val
  have hq : q.val ∈ actualNormalZeroImage G ∪
      (actualOriginalNormalEndImage G false ∪ actualOriginalNormalEndImage G true) := q.property
  rcases hq with hz | (hf | ht)
  · rcases hz with ⟨p, hp⟩
    have hs : x.val.val ∈ range (surfaceMap d) := by
      rw [hval, ← hp, relativeLiftNormalMap_zero]
      exact ⟨p, rfl⟩
    rw [actualRelativeCoreInverse_eq_surface G x hs]
    have he : (⟨x.val.val, hs⟩ : range (surfaceMap d)) = ⟨surfaceMap d p, ⟨p, rfl⟩⟩ := by
      apply Subtype.ext
      rw [hval, ← hp, relativeLiftNormalMap_zero]
    rw [he, actualSurfaceZeroInverse_surfaceMap]
    exact hp
  · have hy : x.val.val ∈ actualOriginalOpenEndTube d false := by
      rw [hval]
      rcases hf with ⟨⟨p, t⟩, hp⟩
      rw [← hp, (relativeLiftNormalMap_originalEnd G false p.val.1 t p.val.2 p.property).2]
      exact ⟨(p, t), rfl⟩
    rw [actualRelativeCoreInverse_eq_end G false x hy, hval]
    exact actualOriginalEndInverse_left_inverse G false q.val hf
  · have hy : x.val.val ∈ actualOriginalOpenEndTube d true := by
      rw [hval]
      rcases ht with ⟨⟨p, t⟩, hp⟩
      rw [← hp, (relativeLiftNormalMap_originalEnd G true p.val.1 t p.val.2 p.property).2]
      exact ⟨(p, t), rfl⟩
    rw [actualRelativeCoreInverse_eq_end G true x hy, hval]
    exact actualOriginalEndInverse_left_inverse G true q.val ht

/-- Actual continuous pasting over the three closed target pieces. Their
closedness is relative to the original radial-wall complement, exactly
where the original full open-radius end images become closed. -/
theorem actualRelativeCoreInverse_continuous (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    Continuous (actualRelativeCoreInverse G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  let A := ↥(originalRelativeTargetCore d)
  let AS : Set A := (Subtype.val : A → originalWallComplement d) ⁻¹'
    originalRelativeSurfaceBranch d
  let AE : Bool → Set A := fun side =>
    (Subtype.val : A → originalWallComplement d) ⁻¹' originalRelativeEndBranch d side
  have hSclosed : IsClosed AS :=
    (originalRelativeSurfaceBranch_isClosed G).preimage continuous_subtype_val
  have hEclosed (side : Bool) : IsClosed (AE side) :=
    (originalRelativeEndBranch_isClosed G side).preimage continuous_subtype_val
  have hScont : ContinuousOn (actualRelativeCoreInverse G) AS := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let b : AS → range (surfaceMap d) := fun x => ⟨x.val.val.val, x.property⟩
    have hval : Continuous (fun x : AS => x.val.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hb : Continuous b := hval.subtype_mk _
    have he : AS.domRestrict (actualRelativeCoreInverse G) = actualSurfaceZeroInverse G ∘ b := by
      funext x
      exact actualRelativeCoreInverse_eq_surface G x.val x.property
    rw [he]
    exact (actualSurfaceZeroInverse_continuous G).comp hb
  have hEcont (side : Bool) : ContinuousOn (actualRelativeCoreInverse G) (AE side) := by
    have hval : Continuous (fun x : A => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hcomp : ContinuousOn (fun x : A => actualOriginalEndInverse G side x.val.val)
        (AE side) :=
      (actualOriginalEndInverse_continuousOn G side).comp hval.continuousOn
        (fun x hx => actualOriginalOpenEndTube_subset_closedEnd d side hx)
    exact hcomp.congr (fun x hx => actualRelativeCoreInverse_eq_end G side x hx)
  have hcont := hScont.union_of_isClosed
    ((hEcont false).union_of_isClosed (hEcont true) (hEclosed false) (hEclosed true))
    hSclosed ((hEclosed false).union (hEclosed true))
  have hcover : AS ∪ (AE false ∪ AE true) = univ := by
    ext x
    constructor
    · intro hx
      trivial
    · intro hx
      exact x.property
  rw [hcover] at hcont
  exact continuousOn_univ.mp hcont

/-- The actual homeomorphism with forward map exactly F_L on the whole
prescribed union, in the SAME normal topology and SAME original target core. -/
def actualPrescribedCoreHomeomorph (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    actualZeroAndOriginalNormalEnds G ≃ₜ originalRelativeTargetCore d := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  exact
    { toFun := actualPrescribedCoreMap G
      invFun := fun x => ⟨actualRelativeCoreInverse G x,
        actualRelativeCoreInverse_mem_prescribed G x⟩
      left_inv := by
        intro q
        apply Subtype.ext
        exact actualRelativeCoreInverse_left_inverse G q
      right_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        exact actualRelativeCoreInverse_map_eq G x
      continuous_toFun := actualPrescribedCoreMap_continuous G
      continuous_invFun := (actualRelativeCoreInverse_continuous G).subtype_mk _ }

/-- The actual enlarged closed-embedding supplier in the ORIGINAL wall
complement. It follows from the constructed inverse and both identities,
then the separately proved actual closed target inclusion. -/
theorem actualPrescribedCoreMap_isClosedEmbedding (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    IsClosedEmbedding (fun q : actualZeroAndOriginalNormalEnds G =>
      (actualPrescribedCoreMap G q).val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  change IsClosedEmbedding
    ((Subtype.val : originalRelativeTargetCore d → originalWallComplement d) ∘
      actualPrescribedCoreHomeomorph G)
  exact (originalRelativeTargetCore_subtype_isClosedEmbedding G).comp
    (actualPrescribedCoreHomeomorph G).isClosedEmbedding

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore
end

end

/- Frozen original body 04: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink -/
section

/-!
The actual enlarged relative injective shrinking for the SAME F_L, preserving
EVERY original zero and BOTH ENTIRE original open-radius normal end images
for ALL original EndTime, including zero.

The source is restricted to D_L intersect F_L inverse-image of the original
radial-wall complement. Its openness follows from actual smoothness on D_L;
no global continuity of off-domain flow defaults is used. The actual enlarged
closed embedding is transported through the evident source subtype equality.
The actual end IFT supplies a local-homeomorphism neighborhood of the entire
prescribed union. The unchanged qualified noncompact shrinking theorem is
then applied ONCE in these original open subspaces.

The resulting open set in the original normal total space contains the full
prescribed union, lies in the SAME original D_L, and makes literal F_L an
injective open embedding with its existing smoothness. Its values on the
whole original zero image and full original end parameter ranges are retained
explicitly. No smaller end radius, deletion of time zero, replacement map,
assumed inverse, assumed closed embedding, or compact source is introduced.

Smooth inverse and the remaining original metric/positive convention and
geometric contracts are separate obligations. Candidate source: actual native
execution, same-source strict qualification, restoration and adoption are
not asserted by this file.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection
open KnotHolonomy.ContractRevision20261025.NativeNoncompactInjectiveNeighborhood
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalTarget
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalClosedCore

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink.relativeLiftWallDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink.relativeLiftWallDomain_isOpen,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink.prescribedNormals_subset_wallDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink.relativeLiftWallMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink.relativeLiftWallMap_continuous,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink.relativeLiftWallPrescribed,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink.relativeLiftWallPrescribedHomeomorph,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink.relativeLiftWallPrescribed_isClosedEmbedding,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink.relativeLiftNormalMap_exists_injective_neighborhood_all_originalEnds
  ] do
    if env.contains name then
      throwError "Actual end-preserving relative-normal shrinking declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink

variable {K : Representative} {d : ImmersedDisk K}

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))

/-- The exact actual D_L restricted only by the original wall complement. -/
def relativeLiftWallDomain (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Set (ActualNormalTotalSpace G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact relativeLiftNormalDomain G ∩
    (relativeLiftNormalMap G) ⁻¹' (originalWallComplement d : Set (Ambient d))

/-- Only continuity on the true original D_L is used to prove openness. -/
theorem relativeLiftWallDomain_isOpen (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    IsOpen (relativeLiftWallDomain G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (relativeLiftNormalMap_contMDiffOn G).continuousOn.isOpen_inter_preimage
    (relativeLiftNormalDomain_isOpen G) (originalWallComplement d).isOpen

theorem prescribedNormals_subset_wallDomain (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualZeroAndOriginalNormalEnds G ⊆ relativeLiftWallDomain G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q hq
  exact ⟨prescribedNormals_subset_domain G hq,
    prescribedNormals_map_mem_wallComplement G q hq⟩

/-- The forward map is literally F_L between the proven open subspaces. -/
def relativeLiftWallMap (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    relativeLiftWallDomain G → originalWallComplement d := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => ⟨relativeLiftNormalMap G q.val, q.property.2⟩

theorem relativeLiftWallMap_continuous (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    Continuous (relativeLiftWallMap G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have h : Continuous ((relativeLiftWallDomain G).domRestrict (relativeLiftNormalMap G)) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((relativeLiftNormalMap_contMDiffOn G).continuousOn.mono (fun _ hq => hq.1))
  exact h.subtype_mk _

/-- The same whole prescribed union in the actual open source subtype. -/
def relativeLiftWallPrescribed (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Set (relativeLiftWallDomain G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (Subtype.val : relativeLiftWallDomain G → ActualNormalTotalSpace G) ⁻¹'
    actualZeroAndOriginalNormalEnds G

/-- Only the subtype bookkeeping changes; the underlying normal point and
its original topology are unchanged. All prescribed points belong to D'. -/
def relativeLiftWallPrescribedHomeomorph (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    relativeLiftWallPrescribed G ≃ₜ actualZeroAndOriginalNormalEnds G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  exact
    { toFun := fun q => ⟨q.val.val, q.property⟩
      invFun := fun q => ⟨⟨q.val, prescribedNormals_subset_wallDomain G q.property⟩, q.property⟩
      left_inv := by
        intro q
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := by
        intro q
        apply Subtype.ext
        rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have h : Continuous (fun q : actualZeroAndOriginalNormalEnds G =>
            (⟨q.val, prescribedNormals_subset_wallDomain G q.property⟩ : relativeLiftWallDomain G)) :=
          continuous_subtype_val.subtype_mk _
        exact h.subtype_mk _ }

/-- The actual enlarged closed embedding, transported to the actual open
source subtype. Its source is not assumed globally closed or compact. -/
theorem relativeLiftWallPrescribed_isClosedEmbedding (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    IsClosedEmbedding ((relativeLiftWallPrescribed G).domRestrict (relativeLiftWallMap G)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  change IsClosedEmbedding
    ((fun q : actualZeroAndOriginalNormalEnds G => (actualPrescribedCoreMap G q).val) ∘
      relativeLiftWallPrescribedHomeomorph G)
  exact (actualPrescribedCoreMap_isClosedEmbedding G).comp
    (relativeLiftWallPrescribedHomeomorph G).isClosedEmbedding

/-- Apply the unchanged qualified noncompact shrinking theorem once, to
the actual same-map enlarged closed embedding and actual local IFT region.
The returned original-space open neighborhood retains the ENTIRE prescribed
union, with the original open radius and ALL original EndTime including zero.
The original surface and end values are displayed explicitly in the result. -/
theorem relativeLiftNormalMap_exists_injective_neighborhood_all_originalEnds (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ N : Set (ActualNormalTotalSpace G),
      IsOpen N ∧ actualZeroAndOriginalNormalEnds G ⊆ N ∧ N ⊆ relativeLiftNormalDomain G ∧
      Set.InjOn (relativeLiftNormalMap G) N ∧
      IsOpenEmbedding (N.domRestrict (relativeLiftNormalMap G)) ∧
      ContMDiffOn IN (𝓡 4) ∞ (relativeLiftNormalMap G) N ∧
      (∀ p : Surface d,
        zeroSection (Model 2) (ActualNormalQuotient G) p ∈ N ∧
        relativeLiftNormalMap G (zeroSection (Model 2) (ActualNormalQuotient G) p) =
          surfaceMap d p) ∧
      ∀ (side : Bool) (c : Circle) (t : EndTime) (v : N2),
        ‖v‖ < tubeRadius (endKnot (K := K) side) →
        originalEndQuotientParameter G side c t v ∈ N ∧
        relativeLiftNormalMap G (originalEndQuotientParameter G side c t v) =
          originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI : LocallyCompactSpace (Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Ambient d)
  letI : LocallyCompactSpace (originalWallComplement d) :=
    (originalWallComplement d).isOpen.locallyCompactSpace
  letI : SigmaCompactSpace (originalWallComplement d) := inferInstance
  letI : ParacompactSpace (originalWallComplement d) := inferInstance
  obtain ⟨W, hWopen, hSW, hWD, hWlocal⟩ :=
    relativeLiftNormalMap_exists_open_localHomeomorph_all_originalEnds G
  let D' := relativeLiftWallDomain G
  let S' := relativeLiftWallPrescribed G
  let W' : Set D' := (Subtype.val : D' → ActualNormalTotalSpace G) ⁻¹' W
  have hD'open : IsOpen D' := relativeLiftWallDomain_isOpen G
  have hW'open : IsOpen W' := hWopen.preimage continuous_subtype_val
  have hS'W' : S' ⊆ W' := fun _ hq => hSW hq
  have hcomp : IsLocalHomeomorphOn
      ((Subtype.val : originalWallComplement d → Ambient d) ∘ relativeLiftWallMap G) W' := by
    change IsLocalHomeomorphOn
      (relativeLiftNormalMap G ∘ (Subtype.val : D' → ActualNormalTotalSpace G)) W'
    exact hWlocal.comp
      hD'open.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun q hq => hq)
  have hcod : IsLocalHomeomorph (Subtype.val : originalWallComplement d → Ambient d) :=
    (originalWallComplement d).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hlocal : IsLocalHomeomorphOn (relativeLiftWallMap G) W' :=
    hcomp.of_comp_left hcod.isLocalHomeomorphOn
      (fun q hq => (relativeLiftWallMap_continuous G).continuousAt)
  obtain ⟨N', hN'open, hS'N', hN'W', hN'inj⟩ :=
    exists_open_injective_neighborhood_within S' W' hW'open hS'W' hlocal
      (relativeLiftWallPrescribed_isClosedEmbedding G)
  let N : Set (ActualNormalTotalSpace G) := (Subtype.val : D' → ActualNormalTotalSpace G) '' N'
  have hNopen : IsOpen N := hD'open.isOpenMap_subtype_val _ hN'open
  have hSN : actualZeroAndOriginalNormalEnds G ⊆ N := by
    intro q hq
    exact ⟨⟨q, prescribedNormals_subset_wallDomain G hq⟩, hS'N' hq, rfl⟩
  have hND : N ⊆ relativeLiftNormalDomain G := by
    rintro q ⟨a, ha, rfl⟩
    exact a.property.1
  have hNW : N ⊆ W := by
    rintro q ⟨a, ha, rfl⟩
    exact hN'W' ha
  have hNinj : Set.InjOn (relativeLiftNormalMap G) N := by
    rintro q ⟨a, ha, rfl⟩ r ⟨b, hb, rfl⟩ hab
    have he : relativeLiftWallMap G a = relativeLiftWallMap G b := Subtype.ext hab
    exact congrArg (Subtype.val : D' → ActualNormalTotalSpace G) (hN'inj ha hb he)
  have hNlocal : IsLocalHomeomorph (N.domRestrict (relativeLiftNormalMap G)) :=
    isLocalHomeomorph_domRestrict hNopen (hWlocal.mono hNW)
  have hNembed : IsOpenEmbedding (N.domRestrict (relativeLiftNormalMap G)) :=
    hNlocal.isOpenEmbedding_of_injective (Set.injOn_iff_injective.mp hNinj)
  refine ⟨N, hNopen, hSN, hND, hNinj, hNembed,
    (relativeLiftNormalMap_contMDiffOn G).mono hND, ?_, ?_⟩
  · intro p
    refine ⟨hSN ?_, relativeLiftNormalMap_zero G p⟩
    exact Or.inl ⟨p, rfl⟩
  · intro side c t v hv
    refine ⟨hSN ?_, (relativeLiftNormalMap_originalEnd G side c t v hv).2⟩
    cases side with
    | false => exact Or.inr (Or.inl ⟨(⟨(c, v), hv⟩, t), rfl⟩)
    | true => exact Or.inr (Or.inr ⟨(⟨(c, v), hv⟩, t), rfl⟩)

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink
end

end

/- Frozen original body 05: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse -/
section

/-!
The SAME actual F_L, with a genuine smooth inverse in the ORIGINAL normal
quotient total topology and original ambient manifold charts. The prior
actual end-preserving shrinking supplies an injective open embedding on N0.
We intersect N0 with the actual derivative-invertible locus inside D_L.
This is an open restriction and still contains the ENTIRE prescribed union:
every zero and both full original open-radius end images, for ALL EndTime
including zero. No further noncompact shrinking theorem is invoked.

The same topological inverse is proved smooth by the concrete original-chart
calculus theorem, using the actual derivative at every point of the final
source. The final open partial homeomorphism has forward function literally
F_L, and the source is proved to identify the original surface exactly with
the actual zero image. Original end values are retained explicitly.

No new norm, quotient topology, metric, Gram operator, connection, preferred
normal convention, or substitute endpoint is introduced. This constructs the
smooth normal-total-space realization needed before actual adapted model
charts. The remaining cone/product/Raw/support/closure and final geometric
contracts are not asserted. Candidate source: native execution, identical-
source strict qualification, external restoration and adoption remain gates.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndInverseFunction
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndPreservingShrink
open KnotHolonomy.ContractRevision20261026.NativeBoundarylessChartSmoothInverse

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse.relativeLiftNormalRegularDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse.relativeLiftNormalRegularDomain_isOpen,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse.prescribedNormals_subset_regularDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse.relativeLiftNormalMap_exists_smooth_inverse_all_originalEnds,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse.actualRelativeNormalHomeomorph,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse.actualRelativeNormalHomeomorph_properties
  ] do
    if env.contains name then
      throwError "Actual relative-normal smooth-inverse declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse

variable {K : Representative} {d : ImmersedDisk K}

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))

/-- The actual flow domain, restricted by invertibility of the ACTUAL full
manifold derivative of the SAME F_L. -/
def relativeLiftNormalRegularDomain (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Set (ActualNormalTotalSpace G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact relativeLiftNormalDomain G ∩
    {q | (mfderiv IN (𝓡 4) (relativeLiftNormalMap G) q).IsInvertible}

/-- Original smoothness on D_L and actual tangent-coordinate continuity
prove openness. No off-domain flow-default continuity is used. -/
theorem relativeLiftNormalRegularDomain_isOpen (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    IsOpen (relativeLiftNormalRegularDomain G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  change q ∈ relativeLiftNormalDomain G ∧
    (mfderiv IN (𝓡 4) (relativeLiftNormalMap G) q).IsInvertible at hq
  have hD : relativeLiftNormalDomain G ∈ 𝓝 q :=
    (relativeLiftNormalDomain_isOpen G).mem_nhds hq.1
  have hF : ContMDiffAt IN (𝓡 4) ∞ (relativeLiftNormalMap G) q :=
    (relativeLiftNormalMap_contMDiffOn G).contMDiffAt hD
  have hregular := mfderiv_isInvertible_eventually IN (𝓡 4) hF hq.2
  exact Filter.inter_mem hD hregular

/-- The original actual zero and end derivative theorems put the ENTIRE
prescribed union into this regular locus, with no radius or time shrink. -/
theorem prescribedNormals_subset_regularDomain (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualZeroAndOriginalNormalEnds G ⊆ relativeLiftNormalRegularDomain G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q hq
  change q ∈ actualNormalZeroImage G ∪
    (actualOriginalNormalEndImage G false ∪ actualOriginalNormalEndImage G true) at hq
  rcases hq with hzero | (hfalse | htrue)
  · rcases hzero with ⟨p, rfl⟩
    exact ⟨relativeLiftNormalDomain_zero_mem G p,
      relativeLiftNormalMap_zero_mfderiv_isInvertible G p⟩
  · rcases hfalse with ⟨⟨p, t⟩, rfl⟩
    exact ⟨(relativeLiftNormalMap_originalEnd G false p.val.1 t p.val.2 p.property).1,
      relativeLiftNormalMap_originalEnd_mfderiv_isInvertible G false
        p.val.1 t p.val.2 p.property⟩
  · rcases htrue with ⟨⟨p, t⟩, rfl⟩
    exact ⟨(relativeLiftNormalMap_originalEnd G true p.val.1 t p.val.2 p.property).1,
      relativeLiftNormalMap_originalEnd_mfderiv_isInvertible G true
        p.val.1 t p.val.2 p.property⟩

/-- A genuine smooth inverse of the SAME F_L, on an open source containing
all prescribed points. The previous noncompact shrink is used once through
its actual output. The only further source restriction is intersection with
the proved actual regular locus, already containing the whole prescribed S. -/
theorem relativeLiftNormalMap_exists_smooth_inverse_all_originalEnds (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ e : OpenPartialHomeomorph (ActualNormalTotalSpace G) (Ambient d),
      (e : ActualNormalTotalSpace G → Ambient d) = relativeLiftNormalMap G ∧
      actualZeroAndOriginalNormalEnds G ⊆ e.source ∧
      e.source ⊆ relativeLiftNormalDomain G ∧
      (∀ q ∈ e.source, (mfderiv IN (𝓡 4) (relativeLiftNormalMap G) q).IsInvertible) ∧
      ContMDiffOn IN (𝓡 4) ∞ e e.source ∧
      ContMDiffOn (𝓡 4) IN ∞ e.symm e.target ∧
      (∀ q ∈ e.source, e q ∈ range (surfaceMap d) ↔ q ∈ actualNormalZeroImage G) ∧
      (∀ p : Surface d,
        zeroSection (Model 2) (ActualNormalQuotient G) p ∈ e.source ∧
        e (zeroSection (Model 2) (ActualNormalQuotient G) p) = surfaceMap d p) ∧
      ∀ (side : Bool) (c : Circle) (t : EndTime) (v : N2),
        ‖v‖ < tubeRadius (endKnot (K := K) side) →
        originalEndQuotientParameter G side c t v ∈ e.source ∧
        e (originalEndQuotientParameter G side c t v) =
          originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let p0 : Surface d := originalEndSurfacePoint d false (1 : Circle)
    ⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl⟩
  letI : Nonempty (ActualNormalTotalSpace G) :=
    ⟨zeroSection (Model 2) (ActualNormalQuotient G) p0⟩
  obtain ⟨N0, hN0open, hSN0, hN0D, hN0inj, hN0embed, hN0smooth, hN0zero, hN0end⟩ :=
    relativeLiftNormalMap_exists_injective_neighborhood_all_originalEnds G
  let e0 : OpenPartialHomeomorph (ActualNormalTotalSpace G) (Ambient d) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict
      (Set.InjOn.toPartialEquiv (relativeLiftNormalMap G) N0 hN0inj)
      hN0smooth.continuousOn hN0embed.isOpenMap hN0open
  let e := e0.restr (relativeLiftNormalRegularDomain G)
  have hsource : e.source = N0 ∩ relativeLiftNormalRegularDomain G :=
    e0.restr_source' _ (relativeLiftNormalRegularDomain_isOpen G)
  have hforward : (e : ActualNormalTotalSpace G → Ambient d) = relativeLiftNormalMap G := rfl
  have hS : actualZeroAndOriginalNormalEnds G ⊆ e.source := by
    intro q hq
    rw [hsource]
    exact ⟨hSN0 hq, prescribedNormals_subset_regularDomain G hq⟩
  have hD : e.source ⊆ relativeLiftNormalDomain G := by
    intro q hq
    exact hN0D ((hsource ▸ hq).1)
  have hregular : ∀ q ∈ e.source,
      (mfderiv IN (𝓡 4) (relativeLiftNormalMap G) q).IsInvertible := by
    intro q hq
    exact ((hsource ▸ hq).2).2
  have hsmooth : ContMDiffOn IN (𝓡 4) ∞ e e.source := by
    rw [hforward]
    exact (relativeLiftNormalMap_contMDiffOn G).mono hD
  have hinverse : ContMDiffOn (𝓡 4) IN ∞ e.symm e.target := by
    intro x hx
    have hy : e.symm x ∈ e.source := e.map_target hx
    have hfe : (mfderiv IN (𝓡 4) e (e.symm x)).IsInvertible := by
      rw [hforward]
      exact hregular (e.symm x) hy
    have h := openPartialHomeomorph_contMDiffAt_symm IN (𝓡 4) e hy
      (hsmooth.contMDiffAt (e.open_source.mem_nhds hy)) hfe
    rw [e.right_inv hx] at h
    exact h.contMDiffWithinAt
  have hzero : ∀ p : Surface d,
      zeroSection (Model 2) (ActualNormalQuotient G) p ∈ e.source ∧
      e (zeroSection (Model 2) (ActualNormalQuotient G) p) = surfaceMap d p := by
    intro p
    refine ⟨hS (Or.inl ⟨p, rfl⟩), ?_⟩
    rw [hforward]
    exact relativeLiftNormalMap_zero G p
  refine ⟨e, hforward, hS, hD, hregular, hsmooth, hinverse, ?_, hzero, ?_⟩
  · intro q hq
    constructor
    · rintro ⟨p, hp⟩
      have heq : q = zeroSection (Model 2) (ActualNormalQuotient G) p :=
        e.injOn hq (hzero p).1 (hp.symm.trans (hzero p).2.symm)
      exact ⟨p, heq.symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, (hzero p).2.symm⟩
  · intro side c t v hv
    refine ⟨hS ?_, ?_⟩
    · cases side with
      | false => exact Or.inr (Or.inl ⟨(⟨(c, v), hv⟩, t), rfl⟩)
      | true => exact Or.inr (Or.inr ⟨(⟨(c, v), hv⟩, t), rfl⟩)
    · rw [hforward]
      exact (relativeLiftNormalMap_originalEnd G side c t v hv).2

/-- The actual chosen smooth normal-total-space realization of literal F_L.
Choice is only of a proved neighborhood/inverse, not of a substitute map. -/
def actualRelativeNormalHomeomorph (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    OpenPartialHomeomorph (ActualNormalTotalSpace G) (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact Classical.choose (relativeLiftNormalMap_exists_smooth_inverse_all_originalEnds G)

/-- Actual properties of that SAME chosen map in the original structures. -/
theorem actualRelativeNormalHomeomorph_properties (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let e := actualRelativeNormalHomeomorph G
    (e : ActualNormalTotalSpace G → Ambient d) = relativeLiftNormalMap G ∧
    actualZeroAndOriginalNormalEnds G ⊆ e.source ∧
    e.source ⊆ relativeLiftNormalDomain G ∧
    (∀ q ∈ e.source, (mfderiv IN (𝓡 4) (relativeLiftNormalMap G) q).IsInvertible) ∧
    ContMDiffOn IN (𝓡 4) ∞ e e.source ∧
    ContMDiffOn (𝓡 4) IN ∞ e.symm e.target ∧
    (∀ q ∈ e.source, e q ∈ range (surfaceMap d) ↔ q ∈ actualNormalZeroImage G) ∧
    (∀ p : Surface d,
      zeroSection (Model 2) (ActualNormalQuotient G) p ∈ e.source ∧
      e (zeroSection (Model 2) (ActualNormalQuotient G) p) = surfaceMap d p) ∧
    ∀ (side : Bool) (c : Circle) (t : EndTime) (v : N2),
      ‖v‖ < tubeRadius (endKnot (K := K) side) →
      originalEndQuotientParameter G side c t v ∈ e.source ∧
      e (originalEndQuotientParameter G side c t v) =
        originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact Classical.choose_spec (relativeLiftNormalMap_exists_smooth_inverse_all_originalEnds G)

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse
end

end

