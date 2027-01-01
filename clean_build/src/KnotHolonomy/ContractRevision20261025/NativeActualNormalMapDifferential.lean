import KnotHolonomy.ContractRevision20261025.NativeActualNormalMapFlowBundle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
The full derivative of the SAME actual normal map at its original zero
section.  The source coordinates are the actual preferred vector-bundle
chart: the original quotient trivialization followed by the actual surface
extChart and the identity on its model fiber.  Its horizontal and vertical
inverse-coordinate formulas are proved before any derivative is identified.

Every geometrically used equivalence below comes from a genuine tangent or
quotient trivialization at the SAME point.  The technical tangentSpaceCastModel
appears only in the explicitly proved conversion of the chosen chart's actual
differential, and in rewriting mathlib's defining formula for mfderiv.  No
norm is installed on an original tangent or quotient fiber.

The horizontal derivative is the actual surface derivative; the vertical
derivative follows from the actual flow ray germ.  Their direct sum is the
already constructed actualSurfaceNormalEquiv.  Invertibility of F is a
conclusion, not an input.  This source is conditional on an actual A/U and
the original smooth/zero/ray facts supplied by its flow construction; it
does not assert the existence of a different flow, a relative-end lift, or
prescribed end/cone identities.  The imported F15 successor is not yet a
qualified owner at authoring time.  No execution is claimed here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalRepresentativeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition


namespace KnotHolonomy.ContractRevision20261025.NativeActualNormalMapDifferential

section ActualPreferredChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The genuine tangent trivialization at its own base point. -/
def preferredChartEquiv (p : M) : TangentSpace I p ≃L[ℝ] E :=
  (trivializationAt E (TangentSpace I : M → Type _) p).continuousLinearEquivAt ℝ p
    (mem_baseSet_trivializationAt E (TangentSpace I) p)

/-- Its map is the actual derivative of that same chosen extChart, followed
only by the canonical tangent identification of the normed TARGET space. -/
theorem preferredChartEquiv_actual_derivative (p : M) :
    (preferredChartEquiv I p : TangentSpace I p →L[ℝ] E) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I p p)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, E) (extChartAt I p) p) := by
  change ((trivializationAt E (TangentSpace I : M → Type _) p).continuousLinearEquivAt
    ℝ p (mem_baseSet_trivializationAt E (TangentSpace I) p) :
      TangentSpace I p →L[ℝ] E) = _
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq']
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H p)]
  all_goals rfl

/-- Foundational conversion at exactly the selected chart's base point.
This follows from the real self-transition identity of the tangent bundle;
an unrelated type-copy map is never selected as a geometric derivative. -/
theorem preferredChartEquiv_model_conversion (p : M) :
    preferredChartEquiv I p = tangentSpaceCastModel I p := by
  ext v
  change (trivializationAt E (TangentSpace I : M → Type _) p
    (TotalSpace.mk' E p v)).2 = tangentSpaceCastModel I p v
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange I p p p v = tangentSpaceCastModel I p v
  rw [tangentCoordChange_self (mem_extChartAt_source p)]
  all_goals rfl

end ActualPreferredChart

variable {K : Representative} {d : ImmersedDisk K}

local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))

/-- The actual product chart sends its original zero to (base-chart point,0). -/
theorem normalZero_extChart (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p)
        (zeroSection (Model 2) (ActualNormalQuotient G) p) =
      (extChartAt (𝓡 2) p p, (0 : Model 2)) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  rw [FiberBundle.extChartAt]
  change ((extChartAt (𝓡 2) p)
      ((trivializationAt (Model 2) (ActualNormalQuotient G) p)
        (zeroSection (Model 2) (ActualNormalQuotient G) p)).1,
    ((trivializationAt (Model 2) (ActualNormalQuotient G) p)
      (zeroSection (Model 2) (ActualNormalQuotient G) p)).2) = _
  rw [Bundle.Trivialization.zeroSection ℝ _
    (mem_baseSet_trivializationAt (Model 2) (ActualNormalQuotient G) p)]

/-- On the TRUE base chart/trivialization overlap the horizontal slice of
the inverse normal-total chart is the original zero section. -/
theorem normalZero_extChart_symm_zero (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (x : Model 2) (_hx : x ∈ (extChartAt (𝓡 2) p).target)
      (_hN : (extChartAt (𝓡 2) p).symm x ∈
        (trivializationAt (Model 2) (ActualNormalQuotient G) p).baseSet),
      (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p)).symm
        (x, (0 : Model 2)) =
        zeroSection (Model 2) (ActualNormalQuotient G) ((extChartAt (𝓡 2) p).symm x) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x hx hN
  rw [FiberBundle.extChartAt]
  change (trivializationAt (Model 2) (ActualNormalQuotient G) p).toOpenPartialHomeomorph.symm
    ((extChartAt (𝓡 2) p).symm x, (0 : Model 2)) = _
  simpa only [map_zero, Bundle.zeroSection] using
    Bundle.Trivialization.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ)
      (trivializationAt (Model 2) (ActualNormalQuotient G) p)
      ((extChartAt (𝓡 2) p).symm x) hN (0 : Model 2)

/-- The vertical slice of the SAME inverse chart is an actual quotient-fiber
linear equivalence, not a newly identified implementation fiber. -/
theorem normalZero_extChart_symm_fiber (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ v : Model 2,
      (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p)).symm
        (extChartAt (𝓡 2) p p, v) =
        TotalSpace.mk' (Model 2) p
          (((trivializationAt (Model 2) (ActualNormalQuotient G) p).continuousLinearEquivAt
            ℝ p (mem_baseSet_trivializationAt (Model 2) (ActualNormalQuotient G) p)).symm v) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro v
  rw [FiberBundle.extChartAt]
  change (trivializationAt (Model 2) (ActualNormalQuotient G) p).toOpenPartialHomeomorph.symm
    ((extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p), v) = _
  rw [extChartAt_to_inv]
  exact Bundle.Trivialization.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ _
    (mem_baseSet_trivializationAt (Model 2) (ActualNormalQuotient G) p) v

/-- The original df ⊕ R equivalence expressed through the actual chosen
surface tangent chart, quotient fiber chart, and ambient tangent chart. -/
def normalZeroModelEquiv (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (Model 2 × Model 2) ≃ₗ[ℝ] Model 4 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let eQ := (trivializationAt (Model 2) (ActualNormalQuotient G) p).continuousLinearEquivAt
    ℝ p (mem_baseSet_trivializationAt (Model 2) (ActualNormalQuotient G) p)
  exact (((preferredChartEquiv (𝓡 2) p).symm.toLinearEquiv.prodCongr
    eQ.symm.toLinearEquiv).trans (actualSurfaceNormalEquiv G p)).trans
      (preferredChartEquiv (𝓡 4) (Completion.surfaceMap d p)).toLinearEquiv

/-- The full model derivative is computed, not assumed. The two restrictions
come from the original zero identity and the actual vertical-ray derivative. -/
theorem normalMap_model_fderiv (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (A : TangentBundle (𝓡 4) (Completion.Ambient d) → Completion.Ambient d)
      (U : Set (TangentBundle (𝓡 4) (Completion.Ambient d))) (_hU : IsOpen U)
      (_hA : ContMDiffOn (𝓡 4).tangent (𝓡 4) ∞ A U)
      (_hUzero : ∀ a : Completion.Ambient d, TotalSpace.mk' (Model 4) a 0 ∈ U)
      (_hAzero : ∀ a : Completion.Ambient d, A (TotalSpace.mk' (Model 4) a 0) = a)
      (_hRay : ∀ (a : Completion.Ambient d) (v : TangentSpace (𝓡 4) a),
        HasDerivAt (fun t : ℝ => extChartAt (𝓡 4) a
          (A (TotalSpace.mk' (Model 4) a (t • v))))
          (tangentCoordChange (𝓡 4) a a a v) 0)
      (p : Completion.Surface d),
      (fderiv ℝ
        (writtenInExtChartAt IN (𝓡 4) (zeroSection (Model 2) (ActualNormalQuotient G) p)
          (normalMap G A))
        (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p)
          (zeroSection (Model 2) (ActualNormalQuotient G) p))).toLinearMap =
        (normalZeroModelEquiv G p).toLinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro A U hU hA hUzero hAzero hRay p
  let q₀ := zeroSection (Model 2) (ActualNormalQuotient G) p
  let x₀ := extChartAt (𝓡 2) p p
  let F := normalMap G A
  let W := writtenInExtChartAt IN (𝓡 4) q₀ F
  let Wsurface := writtenInExtChartAt (𝓡 2) (𝓡 4) p (Completion.surfaceMap d)
  let L := normalZeroModelEquiv G p
  let eS := preferredChartEquiv (𝓡 2) p
  let eT := preferredChartEquiv (𝓡 4) (Completion.surfaceMap d p)
  let eQ := (trivializationAt (Model 2) (ActualNormalQuotient G) p).continuousLinearEquivAt
    ℝ p (mem_baseSet_trivializationAt (Model 2) (ActualNormalQuotient G) p)
  have hFzero : F q₀ = Completion.surfaceMap d p := normalMap_zero G A hAzero p
  have hcoord : extChartAt IN q₀ q₀ = (x₀, (0 : Model 2)) := normalZero_extChart G p
  have hF : ContMDiffAt IN (𝓡 4) ∞ F q₀ :=
    (normalMap_contMDiffOn G A U hA).contMDiffAt
      ((normalDomain_isOpen G U hU).mem_nhds (normalDomain_zero_mem G U hUzero p))
  have hW : ContDiffAt ℝ ∞ W (x₀, (0 : Model 2)) := by
    simpa only [W, writtenInExtChartAt, ModelWithCorners.range_eq_univ,
      contDiffWithinAt_univ, hcoord] using (contMDiffAt_iff.mp hF).2
  have hWd : DifferentiableAt ℝ W (x₀, (0 : Model 2)) := hW.differentiableAt (by simp)
  let D₀ := fderiv ℝ W (x₀, (0 : Model 2))
  have hsurface : MDifferentiableAt (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p :=
    G.surfaceEmbedding.isImmersion.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hsurfaceDiff : DifferentiableAt ℝ Wsurface x₀ := by
    simpa only [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ]
      using hsurface.differentiableWithinAt_writtenInExtChartAt
  have hWdef : W = (extChartAt (𝓡 4) (Completion.surfaceMap d p)) ∘ F ∘
      (extChartAt IN q₀).symm := by
    dsimp only [W, writtenInExtChartAt]
    rw [hFzero]
  have hhorizontal : (fun x : Model 2 => W (x, (0 : Model 2))) =ᶠ[𝓝 x₀] Wsurface := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 2) p,
      extChartAt_preimage_mem_nhds (I := 𝓡 2)
        ((trivializationAt (Model 2) (ActualNormalQuotient G) p).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt (Model 2) (ActualNormalQuotient G) p))]
      with x hx hN
    rw [hWdef]
    change (extChartAt (𝓡 4) (Completion.surfaceMap d p))
      (F ((extChartAt IN q₀).symm (x, (0 : Model 2)))) = Wsurface x
    rw [normalZero_extChart_symm_zero G p x hx hN]
    simpa only [F, Wsurface, writtenInExtChartAt, Function.comp_apply] using
      congrArg (extChartAt (𝓡 4) (Completion.surfaceMap d p))
        (normalMap_zero G A hAzero ((extChartAt (𝓡 2) p).symm x))
  have hhorizontalD : D₀.comp (ContinuousLinearMap.inl ℝ (Model 2) (Model 2)) =
      fderiv ℝ Wsurface x₀ := by
    have hh : HasFDerivAt (fun x : Model 2 => W (x, (0 : Model 2)))
        (D₀.comp (ContinuousLinearMap.inl ℝ (Model 2) (Model 2))) x₀ := by
      simpa only [D₀, Function.comp_def, ContinuousLinearMap.inl_apply] using
        hWd.hasFDerivAt.comp x₀ (ContinuousLinearMap.inl ℝ (Model 2) (Model 2)).hasFDerivAt
    exact hh.unique (hsurfaceDiff.hasFDerivAt.congr_of_eventuallyEq hhorizontal)
  have hsurfaceModel : ∀ u : Model 2,
      eT (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (eS.symm u)) =
        fderiv ℝ Wsurface x₀ u := by
    intro u
    have heS : eS = tangentSpaceCastModel (𝓡 2) p := preferredChartEquiv_model_conversion _ _
    have heT : eT = tangentSpaceCastModel (𝓡 4) (Completion.surfaceMap d p) :=
      preferredChartEquiv_model_conversion _ _
    rw [heS, heT, hsurface.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    simp only [Wsurface, x₀, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hverticalD : ∀ v : Model 2,
      D₀ (0, v) = eT (actualNormalQuotientRepresentative G p (eQ.symm v)) := by
    intro v
    have hline : HasDerivAt (fun t : ℝ => (x₀, t • v)) ((0 : Model 2), v) 0 := by
      simpa only [one_smul, id] using
        (hasDerivAt_const (0 : ℝ) x₀).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const v)
    have hDline : HasDerivAt (fun t : ℝ => W (x₀, t • v)) (D₀ (0, v)) 0 := by
      simpa only [D₀, Function.comp_def] using
        hWd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have he : (fun t : ℝ => W (x₀, t • v)) =
        (fun t : ℝ => extChartAt (𝓡 4) (Completion.surfaceMap d p)
          (F (TotalSpace.mk' (Model 2) p (t • eQ.symm v)))) := by
      funext t
      rw [hWdef]
      change (extChartAt (𝓡 4) (Completion.surfaceMap d p))
        (F ((extChartAt IN q₀).symm (x₀, t • v))) = _
      rw [normalZero_extChart_symm_fiber G p, map_smul]
    have hray := normalMap_ray_hasDerivAt G A hRay p (eQ.symm v)
    rw [← he] at hray
    have hrate : tangentCoordChange (𝓡 4) (Completion.surfaceMap d p)
        (Completion.surfaceMap d p) (Completion.surfaceMap d p)
          (actualNormalQuotientRepresentative G p (eQ.symm v)) =
        eT (actualNormalQuotientRepresentative G p (eQ.symm v)) := by
      rfl
    rw [hrate] at hray
    exact hDline.unique hray
  have hL : ∀ w : Model 2 × Model 2,
      L w = eT (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (eS.symm w.1) +
        actualNormalQuotientRepresentative G p (eQ.symm w.2)) := by
    intro w
    change eT (actualSurfaceNormalEquiv G p (eS.symm w.1, eQ.symm w.2)) = _
    rw [actualSurfaceNormalEquiv_apply]
  rw [hcoord]
  change D₀.toLinearMap = L.toLinearMap
  apply LinearMap.prod_ext
  · apply LinearMap.ext
    intro u
    change D₀ (u, 0) = L (u, 0)
    calc
      D₀ (u, 0) = fderiv ℝ Wsurface x₀ u :=
        congrArg (fun T : Model 2 →L[ℝ] Model 4 => T u) hhorizontalD
      _ = eT (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (eS.symm u)) :=
        (hsurfaceModel u).symm
      _ = L (u, 0) := by
        rw [hL]
        simp only [map_zero, add_zero]
  · apply LinearMap.ext
    intro v
    change D₀ (0, v) = L (0, v)
    rw [hverticalD, hL]
    simp only [map_zero, zero_add]

/-- The ACTUAL mfderiv of F at the original zero is invertible. The LE is
derived from original df ⊕ R and the proved actual model derivative. -/
theorem normalMap_zero_mfderiv_isInvertible (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (A : TangentBundle (𝓡 4) (Completion.Ambient d) → Completion.Ambient d)
      (U : Set (TangentBundle (𝓡 4) (Completion.Ambient d))) (_hU : IsOpen U)
      (_hA : ContMDiffOn (𝓡 4).tangent (𝓡 4) ∞ A U)
      (_hUzero : ∀ a : Completion.Ambient d, TotalSpace.mk' (Model 4) a 0 ∈ U)
      (_hAzero : ∀ a : Completion.Ambient d, A (TotalSpace.mk' (Model 4) a 0) = a)
      (_hRay : ∀ (a : Completion.Ambient d) (v : TangentSpace (𝓡 4) a),
        HasDerivAt (fun t : ℝ => extChartAt (𝓡 4) a
          (A (TotalSpace.mk' (Model 4) a (t • v))))
          (tangentCoordChange (𝓡 4) a a a v) 0)
      (p : Completion.Surface d),
      (mfderiv IN (𝓡 4) (normalMap G A)
        (zeroSection (Model 2) (ActualNormalQuotient G) p)).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro A U hU hA hUzero hAzero hRay p
  let q₀ := zeroSection (Model 2) (ActualNormalQuotient G) p
  let F := normalMap G A
  let e₀ := preferredChartEquiv IN q₀
  let e₁ := preferredChartEquiv (𝓡 4) (F q₀)
  let L := (normalZeroModelEquiv G p).toContinuousLinearEquiv
  let e := (e₀.trans L).trans e₁.symm
  have hF : ContMDiffAt IN (𝓡 4) ∞ F q₀ :=
    (normalMap_contMDiffOn G A U hA).contMDiffAt
      ((normalDomain_isOpen G U hU).mem_nhds (normalDomain_zero_mem G U hUzero p))
  have hd := normalMap_model_fderiv G A U hU hA hUzero hAzero hRay p
  have he₀ : e₀ = tangentSpaceCastModel IN q₀ := preferredChartEquiv_model_conversion _ _
  have he₁ : e₁ = tangentSpaceCastModel (𝓡 4) (F q₀) :=
    preferredChartEquiv_model_conversion _ _
  refine ⟨e, ?_⟩
  rw [(hF.mdifferentiableAt (by simp)).mfderiv, ModelWithCorners.range_eq_univ,
    fderivWithin_univ]
  apply ContinuousLinearMap.ext
  intro v
  change e₁.symm (L (e₀ v)) =
    (tangentSpaceCastModel (𝓡 4) (F q₀)).symm
      (fderiv ℝ (writtenInExtChartAt IN (𝓡 4) q₀ F) (extChartAt IN q₀ q₀)
        (tangentSpaceCastModel IN q₀ v))
  rw [he₀, he₁]
  apply congrArg (tangentSpaceCastModel (𝓡 4) (F q₀)).symm
  exact (congrArg (fun T : Model 2 × Model 2 →ₗ[ℝ] Model 4 =>
    T (tangentSpaceCastModel IN q₀ v)) hd).symm

end KnotHolonomy.ContractRevision20261025.NativeActualNormalMapDifferential

end
