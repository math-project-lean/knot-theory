import KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift
import KnotHolonomy.ContractRevision20261025.NativeActualNormalMapFlowBundle

/-!
Smoothness of the constructed ORIGINAL whole-seam normal lift, in the SAME
normal total-space topology and ambient tangent bundle. The original inverse
tube, its tangent map and the smooth existing background representative supply
the proof. No smoothness of the desired lift is an input. The totalized formula
is used only on the genuine whole-seam target, whose inclusion of the original
closed end is supplied by the preceding source.

This is a new explicit lift extension. The previous orthogonal representative,
metric, quotient pairing, normalized charts and PositiveNormalConvention are
unchanged. Global relative Hom-section gluing remains a subsequent step.
Candidate source, not natively executed.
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
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift

attribute [local instance] Complex.finrank_real_complex_fact

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamNormalInclusionTotal,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamNormalInclusionTotal_contMDiff,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamNormalCoordinateTotal_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamNormalVelocityTotal,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamNormalVelocityTotal_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamNormalVelocityTotal_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.actualBackgroundLiftCLM,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.actualBackgroundLiftCLM_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.actualBackgroundLiftCLM_class,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamLiftFormula,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamLiftFormula_eq,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamLiftFormula_class,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamLiftFormula_original_velocity,
    `KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth.wholeSeamLiftFormulaTotal_contMDiffOn
  ] do
    if env.contains name then
      throwError "Actual whole-seam smooth-lift declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth

variable {K : Representative} {d : ImmersedDisk K}

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "F4" => (EuclideanSpace ℝ (Fin 1) × N2) × ℝ
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))

def wholeSeamNormalInclusionTotal (d : ImmersedDisk K)
    (z : (Source × SeamTime d) × N2) : TangentBundle wholeSeamTubeModel (Source × SeamTime d) :=
  TotalSpace.mk' F4 z.1 (wholeSeamNormalInclusion z.1 z.2)

/-- Smoothness is assembled from the ORIGINAL circle, normal and time
tangent bundles; only the normal vector-space tangent conversion is used. -/
theorem wholeSeamNormalInclusionTotal_contMDiff (d : ImmersedDisk K) :
    ContMDiff (wholeSeamTubeModel.prod 𝓘(ℝ, N2)) wholeSeamTubeModel.tangent ∞
      (wholeSeamNormalInclusionTotal d) := by
  let D := wholeSeamTubeModel.prod 𝓘(ℝ, N2)
  have hc : ContMDiff D (𝓡 1) ∞
      (fun z : (Source × SeamTime d) × N2 => z.1.1.1) :=
    contMDiff_fst.comp (contMDiff_fst.comp contMDiff_fst)
  have hn : ContMDiff D 𝓘(ℝ, N2) ∞
      (fun z : (Source × SeamTime d) × N2 => z.1.1.2) :=
    contMDiff_snd.comp (contMDiff_fst.comp contMDiff_fst)
  have ht : ContMDiff D 𝓘(ℝ, ℝ) ∞
      (fun z : (Source × SeamTime d) × N2 => z.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hc0 : ContMDiff D (𝓡 1).tangent ∞
      (fun z : (Source × SeamTime d) × N2 =>
        TotalSpace.mk' (Model 1) z.1.1.1 (0 : TangentSpace (𝓡 1) z.1.1.1)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type _)).comp hc
  have ht0 : ContMDiff D 𝓘(ℝ, ℝ).tangent ∞
      (fun z : (Source × SeamTime d) × N2 =>
        TotalSpace.mk' ℝ z.1.2 (0 : TangentSpace 𝓘(ℝ, ℝ) z.1.2)) :=
    (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace 𝓘(ℝ, ℝ) : SeamTime d → Type _)).comp ht
  have hnp : ContMDiff D (𝓘(ℝ, N2).prod 𝓘(ℝ, N2)) ∞
      (fun z : (Source × SeamTime d) × N2 => (z.1.1.2, z.2)) :=
    hn.prodMk contMDiff_snd
  have hnp' : ContMDiff D 𝓘(ℝ, N2).tangent ∞
      (fun z : (Source × SeamTime d) × N2 =>
        (show ModelProd N2 N2 from (z.1.1.2, z.2))) := by
    simp_rw +instances [chartedSpaceSelf_prod] at hnp
    exact hnp
  have hnv : ContMDiff D 𝓘(ℝ, N2).tangent ∞
      (fun z : (Source × SeamTime d) × N2 =>
        TotalSpace.mk' N2 z.1.1.2
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.1.2).symm z.2)) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, N2)) (n := ∞)).comp hnp'
  have hcn : ContMDiff D sourceModel.tangent ∞
      (fun z : (Source × SeamTime d) × N2 =>
        TotalSpace.mk' (E := (TangentSpace sourceModel : Source → Type _)) (Model 1 × N2) z.1.1
          ((0 : TangentSpace (𝓡 1) z.1.1.1),
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1.1.2).symm z.2)) :=
    (contMDiff_equivTangentBundleProd_symm
      (I := 𝓡 1) (I' := 𝓘(ℝ, N2)) (n := ∞)).comp (hc0.prodMk hnv)
  exact (contMDiff_equivTangentBundleProd_symm
    (I := sourceModel) (I' := 𝓘(ℝ, ℝ)) (n := ∞)).comp (hcn.prodMk ht0)

/-- The genuine normal-coordinate derivative is smooth on its actual open
tangent preimage, by smoothness of the original inverse tube. -/
theorem wholeSeamNormalCoordinateTotal_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, N2) ∞
      (fun q : TangentBundle (𝓡 4) (Ambient d) =>
        wholeSeamNormalCoordinate G side q.proj q.snd)
      ((TotalSpace.proj : TangentBundle (𝓡 4) (Ambient d) → Ambient d) ⁻¹'
        (wholeSeamTubeHomeomorph G side).target) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H := wholeSeamTubeHomeomorph G side
  have hT := (wholeSeamNormalFunction_contMDiffOn G side).contMDiffOn_tangentMapWithin
    (m := (⊤ : ℕ∞)) (by simp) H.open_target.uniqueMDiffOn
  have hV := (contMDiff_snd_tangentBundle_modelSpace N2 𝓘(ℝ, N2) (n := ∞)).comp_contMDiffOn hT
  refine hV.congr ?_
  intro q hq
  change NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (wholeSeamNormalFunction G side q.proj)
    (mfderiv (𝓡 4) 𝓘(ℝ, N2) (wholeSeamNormalFunction G side) q.proj q.snd) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (wholeSeamNormalFunction G side q.proj)
        (mfderivWithin (𝓡 4) 𝓘(ℝ, N2) (wholeSeamNormalFunction G side)
          H.target q.proj q.snd)
  rw [mfderivWithin_of_mem_nhds (H.open_target.mem_nhds hq)]

/-- Literal tangent map of the original tube, after its literal inverse. -/
def wholeSeamNormalVelocityTotal (G : Geometry d) (side : Bool)
    (z : Ambient d × N2) :
    letI := G.ambientCharts
    TangentBundle (𝓡 4) (Ambient d) := by
  letI := G.ambientCharts
  exact tangentMap wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
    (wholeSeamNormalInclusionTotal d ((wholeSeamTubeHomeomorph G side).symm z.1, z.2))

theorem wholeSeamNormalVelocityTotal_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, N2)) (𝓡 4).tangent ∞
      (wholeSeamNormalVelocityTotal G side)
      ((wholeSeamTubeHomeomorph G side).target ×ˢ (univ : Set N2)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hI : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, N2))
      (wholeSeamTubeModel.prod 𝓘(ℝ, N2)) ∞
      (fun z : Ambient d × N2 => ((wholeSeamTubeHomeomorph G side).symm z.1, z.2))
      ((wholeSeamTubeHomeomorph G side).target ×ˢ (univ : Set N2)) :=
    (wholeSeamTubeHomeomorph_symm_contMDiffOn G side).prodMap contMDiffOn_id
  have hS := (wholeSeamNormalInclusionTotal_contMDiff d).comp_contMDiffOn hI
  exact ((wholeSeamTubeMap_contMDiff G side).contMDiff_tangentMap
    (m := (⊤ : ℕ∞)) (by simp)).comp_contMDiffOn hS

/-- On the genuine target this is exactly the velocity in the actual ambient
fiber at a. The base-point equality is the original partial inverse law. -/
theorem wholeSeamNormalVelocityTotal_apply (G : Geometry d) (side : Bool)
    (a : Ambient d) (ha : a ∈ (wholeSeamTubeHomeomorph G side).target) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    wholeSeamNormalVelocityTotal G side (a, v) =
      TotalSpace.mk' (Model 4) a (wholeSeamNormalVelocity G side a v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H := wholeSeamTubeHomeomorph G side
  let z := H.symm a
  have hz : z.1 ∈ extendedDomainOpen (endKnot (K := K) side) := by
    have h := H.map_target ha
    rw [wholeSeamTubeHomeomorph_source] at h
    exact h.1
  have ha' : wholeSeamTubeMap d side z = a := H.right_inv ha
  have hd := wholeSeamNormalVelocity_original_derivative G side z hz v
  change TotalSpace.mk' (Model 4) (wholeSeamTubeMap d side z)
    (mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side) z
      (wholeSeamNormalInclusion z v)) = _
  rw [← hd, ha']

/-- The unchanged background representative, made continuous through the
proved ORIGINAL model-to-quotient equivalence. No fiber norm is installed. -/
def actualBackgroundLiftCLM (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ActualNormalQuotient G p →L[ℝ] TangentSpace (𝓡 4) (surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let e : Model 2 ≃L[ℝ] ActualNormalQuotient G p := actualNormalFiberContinuousEquiv G p
  let L : Model 2 →ₗ[ℝ] TangentSpace (𝓡 4) (surfaceMap d p) :=
    (actualNormalQuotientRepresentative G p).comp e.toLinearMap
  exact L.toContinuousLinearMap.comp e.symm.toContinuousLinearMap

theorem actualBackgroundLiftCLM_apply (G : Geometry d) (p : Surface d)
    (q : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualBackgroundLiftCLM G p q = actualNormalQuotientRepresentative G p q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change actualNormalQuotientRepresentative G p
    (actualNormalFiberContinuousEquiv G p ((actualNormalFiberContinuousEquiv G p).symm q)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem actualBackgroundLiftCLM_class (G : Geometry d) (p : Surface d)
    (q : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualSurfaceTangentRange G p).mkQ (actualBackgroundLiftCLM G p q) = q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualBackgroundLiftCLM_apply, actualNormalQuotientRepresentative_class]

/-- Totalized CLM formula; right-inverse and smoothness assertions below are
restricted to the genuine original whole-seam target. -/
def wholeSeamLiftFormula (G : Geometry d) (side : Bool) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ActualNormalQuotient G p →L[ℝ] TangentSpace (𝓡 4) (surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (wholeSeamNormalVelocity G side (surfaceMap d p)).comp
    ((wholeSeamNormalCoordinate G side (surfaceMap d p)).comp (actualBackgroundLiftCLM G p))

theorem wholeSeamLiftFormula_eq (G : Geometry d) (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    wholeSeamLiftFormula G side p = wholeSeamQuotientLift G side p hp := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply ContinuousLinearMap.ext
  intro q
  change wholeSeamNormalVelocity G side (surfaceMap d p)
    (wholeSeamNormalCoordinate G side (surfaceMap d p) (actualBackgroundLiftCLM G p q)) = _
  rw [actualBackgroundLiftCLM_apply]
  exact (wholeSeamQuotientLift_background_formula G side p hp q).symm

theorem wholeSeamLiftFormula_class (G : Geometry d) (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (q : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualSurfaceTangentRange G p).mkQ (wholeSeamLiftFormula G side p q) = q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [wholeSeamLiftFormula_eq G side p hp]
  exact wholeSeamQuotientLift_class G side p hp q

theorem wholeSeamLiftFormula_original_velocity (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    wholeSeamLiftFormula G side p ((actualSurfaceTangentRange G p).mkQ
      (wholeSeamNormalVelocity G side (surfaceMap d p) v)) =
      wholeSeamNormalVelocity G side (surfaceMap d p) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [wholeSeamLiftFormula_eq G side p hp]
  exact wholeSeamQuotientLift_original_velocity G side p hp v

/-- Smoothness of the ACTUAL constructed lift on the original normal bundle.
The original source topology and all quotient fibers are retained. -/
theorem wholeSeamLiftFormulaTotal_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn IN (𝓡 4).tangent ∞
      (fun q : ActualNormalTotalSpace G => TotalSpace.mk' (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (Model 4) (surfaceMap d q.proj)
        (wholeSeamLiftFormula G side q.proj q.snd))
      {q : ActualNormalTotalSpace G |
        surfaceMap d q.proj ∈ (wholeSeamTubeHomeomorph G side).target} := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let H : OpenPartialHomeomorph (Source × SeamTime d) (Ambient d) :=
    wholeSeamTubeHomeomorph G side
  let baseMap : ActualNormalTotalSpace G → Ambient d := fun q => surfaceMap d q.proj
  let R : ActualNormalTotalSpace G → TangentBundle (𝓡 4) (Ambient d) :=
    actualRepresentativeTotal G
  let normalCoord : TangentBundle (𝓡 4) (Ambient d) → N2 :=
    fun w => wholeSeamNormalCoordinate G side w.proj w.snd
  let U : Set (ActualNormalTotalSpace G) := {q | baseMap q ∈ H.target}
  let V : Set (TangentBundle (𝓡 4) (Ambient d)) :=
    (TotalSpace.proj : TangentBundle (𝓡 4) (Ambient d) → Ambient d) ⁻¹' H.target
  have hbase : ContMDiff IN (𝓡 4) ∞ baseMap :=
    G.surfaceEmbedding.isImmersion.contMDiff.comp
      (Bundle.contMDiff_proj (ActualNormalQuotient G))
  have hR : ContMDiff IN (𝓡 4).tangent ∞ R := actualRepresentativeTotal_contMDiff G
  have hC : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, N2) ∞ normalCoord V :=
    wholeSeamNormalCoordinateTotal_contMDiffOn G side
  have hRV : MapsTo R U V := by
    intro q hq
    change baseMap q ∈ H.target
    exact hq
  have hcoord : ContMDiffOn IN 𝓘(ℝ, N2) ∞ (normalCoord ∘ R) U :=
    hC.comp hR.contMDiffOn hRV
  let pairMap : ActualNormalTotalSpace G → Ambient d × N2 :=
    fun q => (baseMap q, (normalCoord ∘ R) q)
  have hpair : ContMDiffOn IN ((𝓡 4).prod 𝓘(ℝ, N2)) ∞ pairMap U :=
    hbase.contMDiffOn.prodMk hcoord
  have hmaps : MapsTo pairMap U (H.target ×ˢ (univ : Set N2)) :=
    fun q hq => ⟨hq, mem_univ _⟩
  have hVelocity : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, N2)) (𝓡 4).tangent ∞
      (wholeSeamNormalVelocityTotal G side) (H.target ×ˢ (univ : Set N2)) :=
    wholeSeamNormalVelocityTotal_contMDiffOn G side
  have hcomp : ContMDiffOn IN (𝓡 4).tangent ∞
      (wholeSeamNormalVelocityTotal G side ∘ pairMap) U :=
    hVelocity.comp hpair hmaps
  have heq : EqOn
      (fun q : ActualNormalTotalSpace G =>
        TotalSpace.mk' (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (Model 4)
          (baseMap q) (wholeSeamLiftFormula G side q.proj q.snd))
      (wholeSeamNormalVelocityTotal G side ∘ pairMap) U := by
    intro q hq
    have hrep : R q =
        TotalSpace.mk' (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (Model 4)
          (baseMap q) (actualNormalQuotientRepresentative G q.proj q.snd) := rfl
    change TotalSpace.mk' (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (Model 4)
      (baseMap q) (wholeSeamLiftFormula G side q.proj q.snd) =
      wholeSeamNormalVelocityTotal G side (baseMap q, normalCoord (R q))
    rw [hrep]
    change TotalSpace.mk' (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (Model 4)
      (baseMap q) (wholeSeamLiftFormula G side q.proj q.snd) =
      wholeSeamNormalVelocityTotal G side
        (baseMap q, wholeSeamNormalCoordinate G side (baseMap q)
          (actualNormalQuotientRepresentative G q.proj q.snd))
    rw [wholeSeamNormalVelocityTotal_apply G side (baseMap q) hq]
    have hback := congrArg
      (fun w : TangentSpace (𝓡 4) (baseMap q) =>
        TotalSpace.mk' (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (Model 4)
          (baseMap q) (wholeSeamNormalVelocity G side (baseMap q)
            (wholeSeamNormalCoordinate G side (baseMap q) w)))
      (actualBackgroundLiftCLM_apply G q.proj q.snd)
    simpa only [wholeSeamLiftFormula, ContinuousLinearMap.comp_apply] using hback
  exact hcomp.congr heq

end KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth
end
