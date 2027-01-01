import KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
Actual smooth relative lift of the SAME original tangent quotient. The Hom
bundle is formed from the original normal quotient bundle and the ordinary
pullback of the original ambient tangent bundle along the original surfaceMap.
No original fiber norm, quotient topology, metric or positive convention is
changed. The local suppliers are the existing smooth background representative
and the newly constructed original whole-seam lift. A proved total-evaluation
smoothness-to-Hom calculus step promotes these actual suppliers to smooth local
sections. Closed original end constraints are singletons; elsewhere the exact
quotient right-inverse equation is affine and convex. The existing partition of
unity theorem therefore constructs a genuine global lift from G alone.

This explicitly extends the previous representative. It is not an equality
claim about that representative and does not alter the old normalMap/FullD.
The same-G df plus this actual constructed lift is proved bijective to supply
later full-differential work. Original end-flow and end-preserving neighborhood
shrinking, cone/product/Raw/support/closure and Euler/intersection completion
are separate later obligations. Candidate source, NOT natively executed.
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
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualTubeTransportCoefficients
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift

variable {K : Representative} {d : ImmersedDisk K}

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))

/-- The SAME original smooth surface map, bundled for the ordinary pullback. -/
abbrev actualSurfaceSmoothMap (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    C^∞⟮𝓡 2, Surface d; 𝓡 4, Ambient d⟯ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact ⟨surfaceMap d, G.surfaceEmbedding.isImmersion.contMDiff⟩

/-- Original ambient tangent fibers at the original surface points. -/
abbrev ActualSurfaceAmbientTangent (G : Geometry d) : Surface d → Type _ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualSurfaceSmoothMap G) *ᵖ (TangentSpace (𝓡 4) : Ambient d → Type _)

local instance surfaceAmbientTangentAddCommGroup (G : Geometry d) (p : Surface d) :
    AddCommGroup (ActualSurfaceAmbientTangent G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact inferInstanceAs (AddCommGroup (TangentSpace (𝓡 4) (surfaceMap d p)))

local instance surfaceAmbientTangentIsTopologicalAddGroup (G : Geometry d) (p : Surface d) :
    IsTopologicalAddGroup (ActualSurfaceAmbientTangent G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact inferInstanceAs (IsTopologicalAddGroup (TangentSpace (𝓡 4) (surfaceMap d p)))

local instance surfaceAmbientTangentContinuousSMul (G : Geometry d) (p : Surface d) :
    ContinuousSMul ℝ (ActualSurfaceAmbientTangent G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact inferInstanceAs (ContinuousSMul ℝ (TangentSpace (𝓡 4) (surfaceMap d p)))

/-- The standard Hom bundle, with original quotient and tangent topologies. -/
abbrev ActualQuotientLiftFiber (G : Geometry d) (p : Surface d) : Type _ :=
  ActualNormalQuotient G p →L[ℝ] ActualSurfaceAmbientTangent G p

/-- Calculus bridge, proved by evaluating on fixed model vectors in the actual
normal trivialization. It is applied below to the genuinely constructed local
suppliers; it is not the final relative-lift theorem. -/
theorem normalLiftSection_contMDiffAt_of_total (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (L : (p : Surface d) → ActualQuotientLiftFiber G p) (U : Set (Surface d))
      (_hU : IsOpen U)
      (_hL : ContMDiffOn IN (𝓡 4).tangent ∞
        (fun q : ActualNormalTotalSpace G => TotalSpace.mk' (Model 4)
          (surfaceMap d q.proj) (L q.proj q.snd))
        ((TotalSpace.proj : ActualNormalTotalSpace G → Surface d) ⁻¹' U))
      (p : Surface d) (_hp : p ∈ U),
      ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 4)) ∞
        (fun x : Surface d => TotalSpace.mk' (E := ActualQuotientLiftFiber G)
          (Model 2 →L[ℝ] Model 4) x (L x)) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro L U hU hL p hp
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro v
  let eQ := trivializationAt (Model 2) (ActualNormalQuotient G) p
  let eT := trivializationAt (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _)
    (surfaceMap d p)
  let qin : Surface d → ActualNormalTotalSpace G :=
    fun x => TotalSpace.mk' (Model 2) x (eQ.symmL ℝ x v)
  have hpQ : p ∈ eQ.baseSet := mem_baseSet_trivializationAt _ _ _
  have hqin : ContMDiffAt (𝓡 2) IN ∞ qin p := by
    apply (eQ.contMDiffAt_iff (by exact eQ.mem_source.mpr hpQ)).mpr
    refine ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
    filter_upwards [eQ.open_baseSet.mem_nhds hpQ] with x hx
    change (eQ (TotalSpace.mk' (Model 2) x (eQ.symmL ℝ x v))).2 = v
    rw [eQ.symmL_apply hx, eQ.apply_mk_symm hx]
  have hLA : ContMDiffAt IN (𝓡 4).tangent ∞
      (fun q : ActualNormalTotalSpace G => TotalSpace.mk' (Model 4)
        (surfaceMap d q.proj) (L q.proj q.snd)) (qin p) :=
    hL.contMDiffAt ((hU.preimage (actualNormalProjection_continuous G)).mem_nhds hp)
  have hout := hLA.comp p hqin
  have hcoords := (Bundle.contMDiffAt_totalSpace.mp hout).2
  refine hcoords.congr_of_eventuallyEq ?_
  have hpT : surfaceMap d p ∈ eT.baseSet := mem_baseSet_trivializationAt _ _ _
  have ht : ∀ᶠ x in 𝓝 p, surfaceMap d x ∈ eT.baseSet :=
    G.surfaceEmbedding.isImmersion.contMDiff.continuous.continuousAt
      (eT.open_baseSet.mem_nhds hpT)
  filter_upwards [ht] with x hx
  change (eT.pullback (actualSurfaceSmoothMap G)).continuousLinearMapAt ℝ x
    (L x (eQ.symmL ℝ x v)) =
      (eT (TotalSpace.mk' (Model 4) (surfaceMap d x) (L x (eQ.symmL ℝ x v)))).2
  rw [(eT.pullback (actualSurfaceSmoothMap G)).continuousLinearMapAt_apply_of_mem
    (R := ℝ) hx]
  all_goals rfl

theorem normalLiftSection_contMDiffOn_of_total (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (L : (p : Surface d) → ActualQuotientLiftFiber G p) (U : Set (Surface d))
      (_hU : IsOpen U)
      (_hL : ContMDiffOn IN (𝓡 4).tangent ∞
        (fun q : ActualNormalTotalSpace G => TotalSpace.mk' (Model 4)
          (surfaceMap d q.proj) (L q.proj q.snd))
        ((TotalSpace.proj : ActualNormalTotalSpace G → Surface d) ⁻¹' U)),
      ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 4)) ∞
        (fun x : Surface d => TotalSpace.mk' (E := ActualQuotientLiftFiber G)
          (Model 2 →L[ℝ] Model 4) x (L x)) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro L U hU hL p hp
  exact (normalLiftSection_contMDiffAt_of_total G L U hU hL p hp).contMDiffWithinAt

/-- Actual background supplier; its established total smoothness is reused. -/
theorem actualBackgroundLiftSection_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 4)) ∞
      (fun x : Surface d => TotalSpace.mk' (E := ActualQuotientLiftFiber G)
        (Model 2 →L[ℝ] Model 4) x (actualBackgroundLiftCLM G x)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hR : ContMDiff IN (𝓡 4).tangent ∞
      (fun q : ActualNormalTotalSpace G => TotalSpace.mk' (Model 4)
        (surfaceMap d q.proj) (actualBackgroundLiftCLM G q.proj q.snd)) := by
    refine (actualRepresentativeTotal_contMDiff G).congr ?_
    intro q
    rw [actualBackgroundLiftCLM_apply]
    all_goals rfl
  intro p
  exact normalLiftSection_contMDiffAt_of_total G (actualBackgroundLiftCLM G) univ isOpen_univ
    (by
      intro q _hq
      exact (hR q).contMDiffWithinAt) p (mem_univ _)

/-- Actual original end supplier; no desired smooth local lift is a premise. -/
theorem wholeSeamLiftSection_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 4)) ∞
      (fun x : Surface d => TotalSpace.mk' (E := ActualQuotientLiftFiber G)
        (Model 2 →L[ℝ] Model 4) x (wholeSeamLiftFormula G side x))
      ((surfaceMap d) ⁻¹' (wholeSeamTubeHomeomorph G side).target) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact normalLiftSection_contMDiffOn_of_total G (wholeSeamLiftFormula G side)
    ((surfaceMap d) ⁻¹' (wholeSeamTubeHomeomorph G side).target)
    ((wholeSeamTubeHomeomorph G side).open_target.preimage
      G.surfaceEmbedding.isImmersion.contMDiff.continuous)
    (wholeSeamLiftFormulaTotal_contMDiffOn G side)

/-- The exact class equation, an affine subspace of the actual Hom fiber. -/
def quotientRightInverseConstraint (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Set (ActualQuotientLiftFiber G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact {L | ∀ q, (actualSurfaceTangentRange G p).mkQ (L q) = q}

theorem quotientRightInverseConstraint_convex (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Convex ℝ (quotientRightInverseConstraint G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro L hL M hM a b _ha _hb hab
  intro q
  change (actualSurfaceTangentRange G p).mkQ (a • L q + b • M q) = q
  rw [map_add, map_smul, map_smul, hL q, hM q, ← add_smul, hab, one_smul]

open scoped Classical in
/-- Closed-end singleton constraints and the exact right-inverse equation
elsewhere. Both end singletons already satisfy that same class equation. -/
def relativeQuotientLiftConstraint (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Set (ActualQuotientLiftFiber G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact if surfaceMap d p ∈ actualClosedEndTube d true then
    {wholeSeamLiftFormula G true p}
  else if surfaceMap d p ∈ actualClosedEndTube d false then
    {wholeSeamLiftFormula G false p}
  else quotientRightInverseConstraint G p

theorem relativeQuotientLiftConstraint_convex (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Convex ℝ (relativeQuotientLiftConstraint G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  classical
  unfold relativeQuotientLiftConstraint
  split_ifs
  · exact convex_singleton _
  · exact convex_singleton _
  · exact quotientRightInverseConstraint_convex G p

theorem relativeQuotientLiftConstraint_subset_rightInverse (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    relativeQuotientLiftConstraint G p ⊆ quotientRightInverseConstraint G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  classical
  intro L hL
  unfold relativeQuotientLiftConstraint at hL
  split_ifs at hL with ht hf
  · have he : L = wholeSeamLiftFormula G true p := mem_singleton_iff.mp hL
    rw [he]
    exact wholeSeamLiftFormula_class G true p (wholeSeamTube_closed_end_subset_target G true ht)
  · have he : L = wholeSeamLiftFormula G false p := mem_singleton_iff.mp hL
    rw [he]
    exact wholeSeamLiftFormula_class G false p (wholeSeamTube_closed_end_subset_target G false hf)
  · exact hL

theorem wholeSeamLift_mem_relativeConstraint (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    wholeSeamLiftFormula G side p ∈ relativeQuotientLiftConstraint G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  classical
  have hright : wholeSeamLiftFormula G side p ∈ quotientRightInverseConstraint G p :=
    wholeSeamLiftFormula_class G side p hp
  cases side with
  | false =>
      have hnot : surfaceMap d p ∉ actualClosedEndTube d true := by
        intro h
        exact Set.disjoint_left.mp (actualWholeSeamTubeOpen_disjoint G)
          (actualClosedEndTube_subset_wholeSeamTube G true h)
          (by simpa only [wholeSeamTubeHomeomorph_target] using hp)
      rw [relativeQuotientLiftConstraint, if_neg hnot]
      by_cases h : surfaceMap d p ∈ actualClosedEndTube d false
      · rw [if_pos h, mem_singleton_iff]
      · rw [if_neg h]
        exact hright
  | true =>
      have hnot : surfaceMap d p ∉ actualClosedEndTube d false := by
        intro h
        exact Set.disjoint_left.mp (actualWholeSeamTubeOpen_disjoint G)
          (by simpa only [wholeSeamTubeHomeomorph_target] using hp)
          (actualClosedEndTube_subset_wholeSeamTube G false h)
      rw [relativeQuotientLiftConstraint]
      by_cases h : surfaceMap d p ∈ actualClosedEndTube d true
      · rw [if_pos h, mem_singleton_iff]
      · rw [if_neg h, if_neg hnot]
        exact hright

/-- The actual local suppliers cover every point of the same original
surface. Closedness excludes prescribed ends from the background neighborhood. -/
theorem exists_local_relativeQuotientLiftConstraint_section (G : Geometry d)
    (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ U ∈ 𝓝 p, ∃ s : (x : Surface d) → ActualQuotientLiftFiber G x,
      ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 4)) ∞
        (fun x => TotalSpace.mk' (E := ActualQuotientLiftFiber G)
          (Model 2 →L[ℝ] Model 4) x (s x)) U ∧
      ∀ x ∈ U, s x ∈ relativeQuotientLiftConstraint G x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  classical
  have hend (side : Bool) (hp : surfaceMap d p ∈ actualClosedEndTube d side) :
      ∃ U ∈ 𝓝 p, ∃ s : (x : Surface d) → ActualQuotientLiftFiber G x,
        ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 4)) ∞
          (fun x => TotalSpace.mk' (E := ActualQuotientLiftFiber G)
            (Model 2 →L[ℝ] Model 4) x (s x)) U ∧
        ∀ x ∈ U, s x ∈ relativeQuotientLiftConstraint G x := by
    let U := (surfaceMap d) ⁻¹' (wholeSeamTubeHomeomorph G side).target
    have hU : IsOpen U := (wholeSeamTubeHomeomorph G side).open_target.preimage
      G.surfaceEmbedding.isImmersion.contMDiff.continuous
    exact ⟨U, hU.mem_nhds (wholeSeamTube_closed_end_subset_target G side hp),
      wholeSeamLiftFormula G side, wholeSeamLiftSection_contMDiffOn G side,
      fun x hx => wholeSeamLift_mem_relativeConstraint G side x hx⟩
  by_cases ht : surfaceMap d p ∈ actualClosedEndTube d true
  · exact hend true ht
  by_cases hf : surfaceMap d p ∈ actualClosedEndTube d false
  · exact hend false hf
  let U := ((surfaceMap d) ⁻¹' actualClosedEndTube d true)ᶜ ∩
    ((surfaceMap d) ⁻¹' actualClosedEndTube d false)ᶜ
  have hU : IsOpen U :=
    ((actualClosedEndTube_isClosed d true).preimage
      G.surfaceEmbedding.isImmersion.contMDiff.continuous).isOpen_compl.inter
      (((actualClosedEndTube_isClosed d false).preimage
        G.surfaceEmbedding.isImmersion.contMDiff.continuous).isOpen_compl)
  refine ⟨U, hU.mem_nhds ⟨ht, hf⟩, actualBackgroundLiftCLM G,
    (actualBackgroundLiftSection_contMDiff G).contMDiffOn, ?_⟩
  intro x hx
  have hxt : surfaceMap d x ∉ actualClosedEndTube d true := hx.1
  have hxf : surfaceMap d x ∉ actualClosedEndTube d false := hx.2
  rw [relativeQuotientLiftConstraint, if_neg hxt, if_neg hxf]
  exact actualBackgroundLiftCLM_class G x

/-- Actual global relative lift, constructed by the existing convex-section
proof. Only the original G is supplied, with its original topological fields. -/
theorem exists_relativeQuotientLiftSection (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ s : Cₛ^∞⟮𝓡 2; (Model 2 →L[ℝ] Model 4), ActualQuotientLiftFiber G⟯,
      ∀ p : Surface d, s p ∈ relativeQuotientLiftConstraint G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI : LocallyCompactSpace (Surface d) := ChartedSpace.locallyCompactSpace (Model 2) (Surface d)
  letI : SigmaCompactSpace (Surface d) := inferInstance
  exact exists_contMDiffSection_forall_mem_convex_of_local (𝓡 2) (n := (⊤ : ℕ∞))
    (ActualQuotientLiftFiber G) (relativeQuotientLiftConstraint G)
    (relativeQuotientLiftConstraint_convex G) (exists_local_relativeQuotientLiftConstraint_section G)

def actualRelativeQuotientLiftSection (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Cₛ^∞⟮𝓡 2; (Model 2 →L[ℝ] Model 4), ActualQuotientLiftFiber G⟯ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact Classical.choose (exists_relativeQuotientLiftSection G)

def actualRelativeQuotientLift (G : Geometry d) (p : Surface d) :
    ActualQuotientLiftFiber G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact actualRelativeQuotientLiftSection G p

/-- The same actual quotient class is lifted at EVERY original surface point. -/
theorem actualRelativeQuotientLift_class (G : Geometry d) (p : Surface d)
    (q : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (actualSurfaceTangentRange G p).mkQ (actualRelativeQuotientLift G p q) = q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have h := Classical.choose_spec (exists_relativeQuotientLiftSection G) p
  exact relativeQuotientLiftConstraint_subset_rightInverse G p h q

/-- Exact original whole-seam lift on each entire prescribed closed end.
In particular no end-time-zero point or later nonnegative time is omitted. -/
theorem actualRelativeQuotientLift_eq_wholeSeam (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ actualClosedEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeQuotientLift G p = wholeSeamLiftFormula G side p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  classical
  have h := Classical.choose_spec (exists_relativeQuotientLiftSection G) p
  change actualRelativeQuotientLift G p ∈ relativeQuotientLiftConstraint G p at h
  cases side with
  | true =>
      rw [relativeQuotientLiftConstraint, if_pos hp, mem_singleton_iff] at h
      exact h
  | false =>
      have ht : surfaceMap d p ∉ actualClosedEndTube d true := by
        intro ht
        exact Set.disjoint_left.mp (actualClosedEndTube_disjoint G) ht hp
      rw [relativeQuotientLiftConstraint, if_neg ht, if_pos hp, mem_singleton_iff] at h
      exact h

/-- The actual global lift recovers every original radial velocity on the
original closed ends, with the same original normal coordinate value. -/
theorem actualRelativeQuotientLift_original_velocity (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ actualClosedEndTube d side) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeQuotientLift G p ((actualSurfaceTangentRange G p).mkQ
      (wholeSeamNormalVelocity G side (surfaceMap d p) v)) =
      wholeSeamNormalVelocity G side (surfaceMap d p) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [actualRelativeQuotientLift_eq_wholeSeam G side p hp]
  exact wholeSeamLiftFormula_original_velocity G side p
    (wholeSeamTube_closed_end_subset_target G side hp) v

/-- The ordinary map from the surface tangent pullback into the ambient tangent bundle. -/
def surfaceAmbientTangentLift (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    TotalSpace (Model 4) (ActualSurfaceAmbientTangent G) → TangentBundle (𝓡 4) (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun y => TotalSpace.mk' (Model 4) (surfaceMap d y.proj) y.snd

theorem surfaceAmbientTangentLift_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, Model 4)) (𝓡 4).tangent ∞
      (surfaceAmbientTangentLift G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  intro y
  have hid : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, Model 4)) ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞
      (id : TotalSpace (Model 4) (ActualSurfaceAmbientTangent G) →
        TotalSpace (Model 4) (ActualSurfaceAmbientTangent G)) y := contMDiffAt_id
  obtain ⟨hb, hc⟩ := Bundle.contMDiffAt_totalSpace.mp hid
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨G.surfaceEmbedding.isImmersion.contMDiff.contMDiffAt.comp y hb, ?_⟩
  change ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, Model 4)) 𝓘(ℝ, Model 4) ∞
    (fun z : TotalSpace (Model 4) (ActualSurfaceAmbientTangent G) =>
      (trivializationAt (Model 4) (ActualSurfaceAmbientTangent G) y.proj z).2) y
  exact hc

/-- Explicit new total lift. The pre-existing actualRepresentativeTotal is unchanged. -/
def actualRelativeQuotientLiftTotal (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → TangentBundle (𝓡 4) (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => TotalSpace.mk' (Model 4) (surfaceMap d q.proj)
    (actualRelativeQuotientLift G q.proj q.snd)

theorem actualRelativeQuotientLiftTotal_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff IN (𝓡 4).tangent ∞ (actualRelativeQuotientLiftTotal G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hproj : ContMDiff IN (𝓡 2) ∞
      (TotalSpace.proj : ActualNormalTotalSpace G → Surface d) :=
    Bundle.contMDiff_proj (F := Model 2) (IB := 𝓡 2) (ActualNormalQuotient G)
  have hs : ContMDiff IN ((𝓡 2).prod 𝓘(ℝ, Model 2 →L[ℝ] Model 4)) ∞
      (fun q : ActualNormalTotalSpace G =>
        TotalSpace.mk' (E := ActualQuotientLiftFiber G) (Model 2 →L[ℝ] Model 4)
          q.proj (actualRelativeQuotientLift G q.proj)) :=
    (actualRelativeQuotientLiftSection G).contMDiff.comp hproj
  have hid : ContMDiff IN IN ∞
      (id : ActualNormalTotalSpace G → ActualNormalTotalSpace G) := contMDiff_id
  have hv : ContMDiff IN ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞
      (fun q : ActualNormalTotalSpace G =>
        TotalSpace.mk' (E := ActualSurfaceAmbientTangent G) (Model 4) q.proj
          (actualRelativeQuotientLift G q.proj q.snd)) :=
    hs.clm_bundle_apply hid
  exact (surfaceAmbientTangentLift_contMDiff G).comp hv

theorem actualRelativeQuotientLiftTotal_zero (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeQuotientLiftTotal G (zeroSection (Model 2) (ActualNormalQuotient G) p) =
      TotalSpace.mk' (Model 4) (surfaceMap d p) 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change TotalSpace.mk' (Model 4) (surfaceMap d p) (actualRelativeQuotientLift G p 0) = _
  rw [map_zero]

theorem actualRelativeQuotientLiftTotal_smul (G : Geometry d) (p : Surface d)
    (t : ℝ) (v : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeQuotientLiftTotal G (TotalSpace.mk' (Model 2) p (t • v)) =
      TotalSpace.mk' (Model 4) (surfaceMap d p) (t • actualRelativeQuotientLift G p v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change TotalSpace.mk' (Model 4) (surfaceMap d p) (actualRelativeQuotientLift G p (t • v)) = _
  rw [map_smul]

/-- The actual original surface derivative plus the constructed relative lift. -/
def actualRelativeSurfaceNormalSum (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    TangentSpace (𝓡 2) p × ActualNormalQuotient G p →ₗ[ℝ]
      TangentSpace (𝓡 4) (surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let L : ActualNormalQuotient G p →L[ℝ] TangentSpace (𝓡 4) (surfaceMap d p) :=
    actualRelativeQuotientLift G p
  exact (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p).toLinearMap.coprod L.toLinearMap

theorem actualRelativeSurfaceNormalSum_class (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ w : TangentSpace (𝓡 2) p × ActualNormalQuotient G p,
      (actualSurfaceTangentRange G p).mkQ (actualRelativeSurfaceNormalSum G p w) = w.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let L : ActualNormalQuotient G p →L[ℝ] TangentSpace (𝓡 4) (surfaceMap d p) :=
    actualRelativeQuotientLift G p
  have hL (q : ActualNormalQuotient G p) : (actualSurfaceTangentRange G p).mkQ (L q) = q :=
    actualRelativeQuotientLift_class G p q
  intro w
  have hz : (actualSurfaceTangentRange G p).mkQ
      (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p w.1) = 0 :=
    (Submodule.Quotient.mk_eq_zero (actualSurfaceTangentRange G p)).mpr ⟨w.1, rfl⟩
  change (actualSurfaceTangentRange G p).mkQ
    (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p w.1 +
      L w.2) = w.2
  rw [map_add, hz, hL, zero_add]

/-- Bijectivity is proved from the class identity and original immersion. -/
theorem actualRelativeSurfaceNormalSum_bijective (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Bijective (actualRelativeSurfaceNormalSum G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let L : ActualNormalQuotient G p →L[ℝ] TangentSpace (𝓡 4) (surfaceMap d p) :=
    actualRelativeQuotientLift G p
  have hL (q : ActualNormalQuotient G p) : (actualSurfaceTangentRange G p).mkQ (L q) = q :=
    actualRelativeQuotientLift_class G p q
  have hD : Injective (mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p) :=
    G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) p
  constructor
  · intro u v h
    have hq : u.2 = v.2 := by
      simpa only [actualRelativeSurfaceNormalSum_class] using
        congrArg (actualSurfaceTangentRange G p).mkQ h
    have ht : mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p u.1 =
        mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v.1 := by
      change mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p u.1 +
        L u.2 =
        mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v.1 +
        L v.2 at h
      rw [hq] at h
      exact add_right_cancel h
    exact Prod.ext (hD ht) hq
  · intro w
    have hm : w - L ((actualSurfaceTangentRange G p).mkQ w) ∈
        actualSurfaceTangentRange G p := by
      apply (Submodule.Quotient.mk_eq_zero (actualSurfaceTangentRange G p)).mp
      change (actualSurfaceTangentRange G p).mkQ
        (w - L ((actualSurfaceTangentRange G p).mkQ w)) = 0
      rw [map_sub, hL, sub_self]
    rcases hm with ⟨v, hv⟩
    change mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v =
      w - L ((actualSurfaceTangentRange G p).mkQ w) at hv
    refine ⟨(v, (actualSurfaceTangentRange G p).mkQ w), ?_⟩
    change mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p v +
      L ((actualSurfaceTangentRange G p).mkQ w) = w
    rw [hv]
    exact sub_add_cancel _ _

def actualRelativeSurfaceNormalEquiv (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (TangentSpace (𝓡 2) p × ActualNormalQuotient G p) ≃ₗ[ℝ]
      TangentSpace (𝓡 4) (surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let D : TangentSpace (𝓡 2) p × ActualNormalQuotient G p →ₗ[ℝ]
      TangentSpace (𝓡 4) (surfaceMap d p) := actualRelativeSurfaceNormalSum G p
  exact LinearEquiv.ofBijective D (actualRelativeSurfaceNormalSum_bijective G p)

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift
end
