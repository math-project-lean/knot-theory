import KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift
import KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport
import KnotHolonomy.ContractRevision20261025.NativeActualNormalMapDifferential
import KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow
import KnotHolonomy.ContractRevision20261025.NativeNormalFullIntegralBundle

/-!
The actual relative-lift normal map for the SAME original geometry G.
Its lift is the already constructed actualRelativeQuotientLift G, its
transport is the already constructed actualRelativeEndTransport G, and its
ambient map is that transport's literal maximal-flow time-one selection.
The normal domain is exactly the inverse image of its true time-one domain.
No transport, lift, flow, smoothness, ray derivative, or invertibility is
an additional input to any of the actual conclusions in this source.

The first six actual preferred-chart lemmas of NativeActualNormalMapDifferential
are reused. The full differential is computed afresh for this actual lift:
its horizontal part is the original df, and its vertical part is the
constructed relative lift L. The actual quotient class identity and original
immersion have already proved df + L bijective; that equivalence supplies
the computed full derivative and its invertibility.

This is an explicit extension. It does not redefine normalMap, identify L
with the background metric representative, alter the original quotient,
or replace an original tube radius by a quotient-metric ball. Original
end-flow equality, end-preserving injective shrinking, smooth inverse,
normal metric/positive-convention compatibility, and the final geometric
contracts remain separate obligations. No native execution is claimed for
this candidate. Its exact source dependencies require their own receipts.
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
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection
open KnotHolonomy.ContractRevision20261025.NativeActualNormalMapDifferential
open KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport
open KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap

variable {K : Representative} {d : ImmersedDisk K}

local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))

/-- Literal composition of this G's actual relative lift with this G's
actual relative transport time-one map. No second flow is selected. -/
def relativeLiftNormalMap (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → Completion.Ambient d := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact transportTimeOneMap (actualRelativeEndTransport G) ∘ actualRelativeQuotientLiftTotal G

/-- The exact domain of the SAME actual composition. Values of the totalized
map outside this preimage are not assigned a flow interpretation. -/
def relativeLiftNormalDomain (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Set (ActualNormalTotalSpace G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact actualRelativeQuotientLiftTotal G ⁻¹'
    transportTimeOneDomain (actualRelativeEndTransport G)

/-- All actual time-one premises are supplied by the same G's already
constructed relative transport, with its actual diagonal identity. -/
theorem relativeLiftTimeOne_properties (G : Completion.Geometry d) :
    letI : TopologicalSpace (Completion.Ambient d) :=
      (fun {t : TopologicalSpace (Completion.Ambient d)}
        (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let κ := actualRelativeEndTransport G
    IsOpen (transportTimeOneDomain κ) ∧
      ContMDiffOn (𝓡 4).tangent (𝓡 4) ∞
        (transportTimeOneMap κ) (transportTimeOneDomain κ) ∧
      (∀ a, TotalSpace.mk' (Model 4) a 0 ∈ transportTimeOneDomain κ ∧
        transportTimeOneMap κ (TotalSpace.mk' (Model 4) a 0) = a) ∧
      ∀ (a : Completion.Ambient d) (v : TangentSpace (𝓡 4) a),
        HasDerivAt (fun t : ℝ => extChartAt (𝓡 4) a
          (transportTimeOneMap κ (TotalSpace.mk' (Model 4) a (t • v))))
          (tangentCoordChange (𝓡 4) a a a v) 0 := by
  letI : TopologicalSpace (Completion.Ambient d) :=
    (fun {t : TopologicalSpace (Completion.Ambient d)}
      (_ : @T2Space (Completion.Ambient d) t) => t) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact givenGeometry_transportTimeOne G (actualRelativeEndTransport G)
    (actualRelativeEndTransport_contMDiff G) (actualRelativeEndTransport_diagonal G)

theorem relativeLiftNormalDomain_isOpen (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    IsOpen (relativeLiftNormalDomain G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (relativeLiftTimeOne_properties G).1.preimage
    (actualRelativeQuotientLiftTotal_contMDiff G).continuous

theorem relativeLiftNormalDomain_zero_mem (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    zeroSection (Model 2) (ActualNormalQuotient G) p ∈ relativeLiftNormalDomain G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change actualRelativeQuotientLiftTotal G
    (zeroSection (Model 2) (ActualNormalQuotient G) p) ∈
      transportTimeOneDomain (actualRelativeEndTransport G)
  rw [actualRelativeQuotientLiftTotal_zero]
  exact ((relativeLiftTimeOne_properties G).2.2.1 (Completion.surfaceMap d p)).1

theorem relativeLiftNormalMap_zero (G : Completion.Geometry d) (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    relativeLiftNormalMap G (zeroSection (Model 2) (ActualNormalQuotient G) p) =
      Completion.surfaceMap d p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change transportTimeOneMap (actualRelativeEndTransport G)
    (actualRelativeQuotientLiftTotal G
      (zeroSection (Model 2) (ActualNormalQuotient G) p)) = _
  rw [actualRelativeQuotientLiftTotal_zero]
  exact ((relativeLiftTimeOne_properties G).2.2.1 (Completion.surfaceMap d p)).2

theorem relativeLiftNormalMap_contMDiffOn (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn IN (𝓡 4) ∞ (relativeLiftNormalMap G) (relativeLiftNormalDomain G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (relativeLiftTimeOne_properties G).2.1.comp
    (actualRelativeQuotientLiftTotal_contMDiff G).contMDiffOn (fun _ hq => hq)

/-- The restriction on the original, possibly noncompact zero image is a
closed embedding because its values are the SAME original surfaceMap. -/
theorem relativeLiftNormalMap_zeroRestriction_isClosedEmbedding (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    IsClosedEmbedding ((actualNormalZeroImage G).domRestrict (relativeLiftNormalMap G)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  exact actualNormalZeroRestriction_isClosedEmbedding G (relativeLiftNormalMap G)
    (relativeLiftNormalMap_zero G)

/-- Every fixed original quotient-fiber ray lies in the true domain near
zero. Its image uses the actual L at the same base point, with no metric
identification or uniform radius. -/
theorem relativeLiftNormalDomain_ray_mem_eventually (G : Completion.Geometry d)
    (p : Completion.Surface d) (v : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ᶠ t in 𝓝 (0 : ℝ),
      TotalSpace.mk' (Model 2) p (t • v) ∈ relativeLiftNormalDomain G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let w := actualRelativeQuotientLift G p v
  have hc : Continuous (fun t : ℝ =>
      TotalSpace.mk' (Model 4) (Completion.surfaceMap d p) (t • w)) :=
    (FiberBundle.totalSpaceMk_isInducing (Model 4)
      (TangentSpace (𝓡 4) : Completion.Ambient d → Type _)
      (Completion.surfaceMap d p)).continuous.comp
        (continuous_id.smul continuous_const)
  have h := relativeLiftTimeOne_properties G
  have hmem : TotalSpace.mk' (Model 4) (Completion.surfaceMap d p) ((0 : ℝ) • w) ∈
      transportTimeOneDomain (actualRelativeEndTransport G) := by
    rw [zero_smul]
    exact (h.2.2.1 (Completion.surfaceMap d p)).1
  filter_upwards [hc.continuousAt (h.1.mem_nhds hmem)] with t ht
  change actualRelativeQuotientLiftTotal G (TotalSpace.mk' (Model 2) p (t • v)) ∈
    transportTimeOneDomain (actualRelativeEndTransport G)
  rw [actualRelativeQuotientLiftTotal_smul]
  exact ht

/-- The actual vertical ray derivative of F_L, at the actual original zero,
is L in the SAME ambient preferred coordinates used by the flow theorem. -/
theorem relativeLiftNormalMap_ray_hasDerivAt (G : Completion.Geometry d)
    (p : Completion.Surface d) (v : ActualNormalQuotient G p) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    HasDerivAt (fun t : ℝ => extChartAt (𝓡 4) (Completion.surfaceMap d p)
      (relativeLiftNormalMap G (TotalSpace.mk' (Model 2) p (t • v))))
      (tangentCoordChange (𝓡 4) (Completion.surfaceMap d p)
        (Completion.surfaceMap d p) (Completion.surfaceMap d p)
        (actualRelativeQuotientLift G p v)) 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have he : (fun t : ℝ => extChartAt (𝓡 4) (Completion.surfaceMap d p)
      (relativeLiftNormalMap G (TotalSpace.mk' (Model 2) p (t • v)))) =
      (fun t : ℝ => extChartAt (𝓡 4) (Completion.surfaceMap d p)
        (transportTimeOneMap (actualRelativeEndTransport G)
          (TotalSpace.mk' (Model 4) (Completion.surfaceMap d p)
            (t • actualRelativeQuotientLift G p v)))) := by
    funext t
    change extChartAt (𝓡 4) (Completion.surfaceMap d p)
      (transportTimeOneMap (actualRelativeEndTransport G)
        (actualRelativeQuotientLiftTotal G (TotalSpace.mk' (Model 2) p (t • v)))) = _
    rw [actualRelativeQuotientLiftTotal_smul]
  rw [he]
  exact (relativeLiftTimeOne_properties G).2.2.2
    (Completion.surfaceMap d p) (actualRelativeQuotientLift G p v)

/-- The actual bijection already obtained from the quotient class identity
is literally df plus the constructed relative lift. -/
theorem relativeLiftSurfaceNormalEquiv_apply (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Lfiber : ActualNormalQuotient G p →L[ℝ]
        TangentSpace (𝓡 4) (Completion.surfaceMap d p) := actualRelativeQuotientLift G p
    ∀ w : TangentSpace (𝓡 2) p × ActualNormalQuotient G p,
      actualRelativeSurfaceNormalEquiv G p w =
        mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p w.1 + Lfiber w.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let Lfiber : ActualNormalQuotient G p →L[ℝ]
      TangentSpace (𝓡 4) (Completion.surfaceMap d p) := actualRelativeQuotientLift G p
  change ∀ w : TangentSpace (𝓡 2) p × ActualNormalQuotient G p,
    actualRelativeSurfaceNormalEquiv G p w =
      mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p w.1 + Lfiber w.2
  intro w
  rfl

/-- Express the ACTUAL df plus L bijection through the original surface
tangent chart, original quotient chart, and original ambient tangent chart. -/
def relativeLiftNormalZeroModelEquiv (G : Completion.Geometry d)
    (p : Completion.Surface d) :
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
    eQ.symm.toLinearEquiv).trans (actualRelativeSurfaceNormalEquiv G p)).trans
      (preferredChartEquiv (𝓡 4) (Completion.surfaceMap d p)).toLinearEquiv

/-- The full model derivative of the actual constructed F_L is df plus L
in the SAME original preferred total-space chart. Both restrictions are
computed from actual zero and ray conclusions; invertibility is not assumed. -/
theorem relativeLiftNormalMap_model_fderiv (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (fderiv ℝ
      (writtenInExtChartAt IN (𝓡 4) (zeroSection (Model 2) (ActualNormalQuotient G) p)
        (relativeLiftNormalMap G))
      (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p)
        (zeroSection (Model 2) (ActualNormalQuotient G) p))).toLinearMap =
      (relativeLiftNormalZeroModelEquiv G p).toLinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let q₀ := zeroSection (Model 2) (ActualNormalQuotient G) p
  let x₀ := extChartAt (𝓡 2) p p
  let F := relativeLiftNormalMap G
  let W := writtenInExtChartAt IN (𝓡 4) q₀ F
  let Wsurface := writtenInExtChartAt (𝓡 2) (𝓡 4) p (Completion.surfaceMap d)
  let L := relativeLiftNormalZeroModelEquiv G p
  let eS := preferredChartEquiv (𝓡 2) p
  let eT := preferredChartEquiv (𝓡 4) (Completion.surfaceMap d p)
  let eQ := (trivializationAt (Model 2) (ActualNormalQuotient G) p).continuousLinearEquivAt
    ℝ p (mem_baseSet_trivializationAt (Model 2) (ActualNormalQuotient G) p)
  have hFzero : F q₀ = Completion.surfaceMap d p := relativeLiftNormalMap_zero G p
  have hcoord : extChartAt IN q₀ q₀ = (x₀, (0 : Model 2)) := normalZero_extChart G p
  have hF : ContMDiffAt IN (𝓡 4) ∞ F q₀ :=
    (relativeLiftNormalMap_contMDiffOn G).contMDiffAt
      ((relativeLiftNormalDomain_isOpen G).mem_nhds (relativeLiftNormalDomain_zero_mem G p))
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
        (relativeLiftNormalMap_zero G ((extChartAt (𝓡 2) p).symm x))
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
      D₀ (0, v) = eT (actualRelativeQuotientLift G p (eQ.symm v)) := by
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
    have hray := relativeLiftNormalMap_ray_hasDerivAt G p (eQ.symm v)
    rw [← he] at hray
    have hrate : tangentCoordChange (𝓡 4) (Completion.surfaceMap d p)
        (Completion.surfaceMap d p) (Completion.surfaceMap d p)
          (actualRelativeQuotientLift G p (eQ.symm v)) =
        eT (actualRelativeQuotientLift G p (eQ.symm v)) := by
      rfl
    rw [hrate] at hray
    exact hDline.unique hray
  let Lfiber : ActualNormalQuotient G p →L[ℝ]
      TangentSpace (𝓡 4) (Completion.surfaceMap d p) := actualRelativeQuotientLift G p
  have hL : ∀ w : Model 2 × Model 2,
      L w = eT (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (eS.symm w.1) +
        Lfiber (eQ.symm w.2)) := by
    intro w
    change eT (actualRelativeSurfaceNormalEquiv G p (eS.symm w.1, eQ.symm w.2)) = _
    rw [relativeLiftSurfaceNormalEquiv_apply]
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
    rfl

/-- The computed model equivalence transported back through the genuine
preferred tangent charts at the source zero and its actual F_L image. -/
def relativeLiftNormalZeroTangentEquiv (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    TangentSpace IN (zeroSection (Model 2) (ActualNormalQuotient G) p) ≃L[ℝ]
      TangentSpace (𝓡 4)
        (relativeLiftNormalMap G (zeroSection (Model 2) (ActualNormalQuotient G) p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let q₀ := zeroSection (Model 2) (ActualNormalQuotient G) p
  exact ((preferredChartEquiv IN q₀).trans
    (relativeLiftNormalZeroModelEquiv G p).toContinuousLinearEquiv).trans
      (preferredChartEquiv (𝓡 4) (relativeLiftNormalMap G q₀)).symm

/-- Equality with the FULL actual manifold differential, rather than just
its vertical restriction. The tangent equivalence was derived from df plus
the actual constructed relative lift and the actual preferred charts. -/
theorem relativeLiftNormalMap_zero_mfderiv (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (relativeLiftNormalZeroTangentEquiv G p).toContinuousLinearMap =
      mfderiv IN (𝓡 4) (relativeLiftNormalMap G)
        (zeroSection (Model 2) (ActualNormalQuotient G) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let q₀ := zeroSection (Model 2) (ActualNormalQuotient G) p
  let F := relativeLiftNormalMap G
  let e₀ := preferredChartEquiv IN q₀
  let e₁ := preferredChartEquiv (𝓡 4) (F q₀)
  let L := (relativeLiftNormalZeroModelEquiv G p).toContinuousLinearEquiv
  have hF : ContMDiffAt IN (𝓡 4) ∞ F q₀ :=
    (relativeLiftNormalMap_contMDiffOn G).contMDiffAt
      ((relativeLiftNormalDomain_isOpen G).mem_nhds (relativeLiftNormalDomain_zero_mem G p))
  have hd := relativeLiftNormalMap_model_fderiv G p
  have he₀ : e₀ = tangentSpaceCastModel IN q₀ := preferredChartEquiv_model_conversion _ _
  have he₁ : e₁ = tangentSpaceCastModel (𝓡 4) (F q₀) :=
    preferredChartEquiv_model_conversion _ _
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

/-- Invertibility follows for the actual whole derivative at every original
zero, with G as its only geometric input. -/
theorem relativeLiftNormalMap_zero_mfderiv_isInvertible (G : Completion.Geometry d)
    (p : Completion.Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (mfderiv IN (𝓡 4) (relativeLiftNormalMap G)
      (zeroSection (Model 2) (ActualNormalQuotient G) p)).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact ⟨relativeLiftNormalZeroTangentEquiv G p, relativeLiftNormalMap_zero_mfderiv G p⟩

/-- Actual same-G supplier for the subsequent inverse-function and domain
arguments. Every constituent is a proved conclusion for the literal F_L and
its literal domain; no generic lift/flow or desired end equality is an input. -/
theorem relativeLiftNormalMap_properties (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    IsOpen (relativeLiftNormalDomain G) ∧
      ContMDiffOn IN (𝓡 4) ∞ (relativeLiftNormalMap G) (relativeLiftNormalDomain G) ∧
      (∀ p : Completion.Surface d,
        zeroSection (Model 2) (ActualNormalQuotient G) p ∈ relativeLiftNormalDomain G ∧
        relativeLiftNormalMap G (zeroSection (Model 2) (ActualNormalQuotient G) p) =
          Completion.surfaceMap d p ∧
        (mfderiv IN (𝓡 4) (relativeLiftNormalMap G)
          (zeroSection (Model 2) (ActualNormalQuotient G) p)).IsInvertible) ∧
      IsClosedEmbedding ((actualNormalZeroImage G).domRestrict (relativeLiftNormalMap G)) ∧
      ∀ (p : Completion.Surface d) (v : ActualNormalQuotient G p),
        HasDerivAt (fun t : ℝ => extChartAt (𝓡 4) (Completion.surfaceMap d p)
          (relativeLiftNormalMap G (TotalSpace.mk' (Model 2) p (t • v))))
          (tangentCoordChange (𝓡 4) (Completion.surfaceMap d p)
            (Completion.surfaceMap d p) (Completion.surfaceMap d p)
            (actualRelativeQuotientLift G p v)) 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact ⟨relativeLiftNormalDomain_isOpen G, relativeLiftNormalMap_contMDiffOn G,
    (fun p => ⟨relativeLiftNormalDomain_zero_mem G p, relativeLiftNormalMap_zero G p,
      relativeLiftNormalMap_zero_mfderiv_isInvertible G p⟩),
    relativeLiftNormalMap_zeroRestriction_isClosedEmbedding G,
    relativeLiftNormalMap_ray_hasDerivAt G⟩

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap
end


/-!
Joint smoothness of the actual quotient projection on the ORIGINAL ambient
tangent pullback along the ORIGINAL surfaceMap. The target is the SAME
actualNormalTotalTopology and original actual quotient bundle. Fiberwise
continuity of mkQ is not used as a substitute for joint regularity.

In one fixed original normalized chart, the target bundle coordinate of
mkQ is proved to be normalProjection after the actual inverse-chart tangent
map. Smoothness follows from that actual tangent map and the original
pullback evaluation map. No replacement topology or normal norm is installed.
Candidate source, not natively executed or adopted.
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
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift


namespace KnotHolonomy.ContractRevision20261026.NativeActualNormalQuotientProjection

variable {K : Representative} {d : ImmersedDisk K}

local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "IP" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 4))

/-- The inverse of the SAME actual adapted-chart differential is the actual
inverse-chart derivative, with only its normed-space target tangent converted
canonically. This follows from the true local inverse identity. -/
theorem chartDifferentialEquiv_symm_inverseDerivative (G : Geometry d)
    (C : AdaptedNormalChart G) (p : Surface d) (hp : surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) (surfaceMap d p),
      (chartDifferentialEquiv G C p hp).symm v =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (surfaceCoordinates G C p)
          (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm (surfaceMap d p) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  have hC : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) C.chart
      (C.chart.symm (surfaceMap d p)) :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds
      (C.chart.map_target hp))).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm (surfaceMap d p) :=
    (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hp)).mdifferentiableAt
      (by simp)
  have he : C.chart ∘ C.chart.symm =ᶠ[𝓝 (surfaceMap d p)] id := by
    filter_upwards [C.chart.open_target.mem_nhds hp] with x hx
    exact C.chart.right_inv hx
  have hc := mfderiv_comp_apply (surfaceMap d p) hC hI v
  rw [he.mfderiv_eq, mfderiv_id] at hc
  change v =
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart (surfaceCoordinates G C p))
      ((mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm (surfaceMap d p)) v) at hc
  apply (chartDifferentialEquiv G C p hp).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, chartDifferentialEquiv_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  exact hc

/-- Actual inverse-chart tangent coordinates on the original ambient tangent
bundle; assertions of regularity are restricted to the actual chart target. -/
def chartInverseTangentCoordinates (G : Geometry d) (C : AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentBundle (𝓡 4) (Ambient d) → Model 4 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun q => NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm q.proj)
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm q.proj q.snd)

theorem chartInverseTangentCoordinates_contMDiffOn (G : Geometry d)
    (C : AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞ (chartInverseTangentCoordinates G C)
      ((TotalSpace.proj : TangentBundle (𝓡 4) (Ambient d) → Ambient d) ⁻¹'
        C.chart.target) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hT := C.smooth_inverse.contMDiffOn_tangentMapWithin
    (m := (⊤ : ℕ∞)) (by simp) C.chart.open_target.uniqueMDiffOn
  have hV := (contMDiff_snd_tangentBundle_modelSpace (Model 4) 𝓘(ℝ, Model 4)
    (n := ∞)).comp_contMDiffOn hT
  refine hV.congr ?_
  intro q hq
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm q.proj)
      (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm q.proj q.snd) =
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm q.proj)
      (mfderivWithin (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm C.chart.target q.proj q.snd)
  rw [mfderivWithin_of_mem_nhds (C.chart.open_target.mem_nhds hq)]

/-- Literal fiberwise quotient projection, now regarded as one total-space
map from the original ambient tangent pullback to the original normal bundle. -/
def actualSurfaceTangentQuotientTotal (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    TotalSpace (Model 4) (ActualSurfaceAmbientTangent G) → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => TotalSpace.mk' (Model 2) q.proj
    ((actualSurfaceTangentRange G q.proj).mkQ q.snd)

theorem actualSurfaceTangentQuotientTotal_apply (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 4) (surfaceMap d p),
      actualSurfaceTangentQuotientTotal G
        (TotalSpace.mk' (E := ActualSurfaceAmbientTangent G) (Model 4) p v) =
      TotalSpace.mk' (Model 2) p ((actualSurfaceTangentRange G p).mkQ v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  rfl

/-- Joint smoothness in both the original base point and original tangent
vector, proved in the SAME original quotient trivialization. -/
theorem actualSurfaceTangentQuotientTotal_contMDiff (G : Geometry d) :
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
    ContMDiff IP IN ∞ (actualSurfaceTangentQuotientTotal G) := by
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
  intro q₀
  let p₀ := q₀.proj
  let C := givenNormalizedNormalCharts G p₀
  have hp : surfaceMap d p₀ ∈ C.chart.target := givenNormalizedNormalCharts_cover G p₀
  have hproj : ContMDiff IP (𝓡 2) ∞
      (TotalSpace.proj : TotalSpace (Model 4) (ActualSurfaceAmbientTangent G) → Surface d) :=
    Bundle.contMDiff_proj (ActualSurfaceAmbientTangent G)
  have hbase : ContMDiff IP (𝓡 4) ∞
      (fun q : TotalSpace (Model 4) (ActualSurfaceAmbientTangent G) => surfaceMap d q.proj) :=
    G.surfaceEmbedding.isImmersion.contMDiff.comp hproj
  have hopen : IsOpen
      ((TotalSpace.proj : TangentBundle (𝓡 4) (Ambient d) → Ambient d) ⁻¹'
        C.chart.target) :=
    C.chart.open_target.preimage
      (FiberBundle.continuous_proj (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _))
  have hchart : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (chartInverseTangentCoordinates G C) (surfaceAmbientTangentLift G q₀) :=
    (chartInverseTangentCoordinates_contMDiffOn G C).contMDiffAt (hopen.mem_nhds hp)
  have hcoord : ContMDiffAt IP 𝓘(ℝ, Model 4) ∞
      (chartInverseTangentCoordinates G C ∘ surfaceAmbientTangentLift G) q₀ :=
    hchart.comp q₀ (surfaceAmbientTangentLift_contMDiff G).contMDiffAt
  have hn : ContMDiffAt IP 𝓘(ℝ, Model 2) ∞
      (fun q => normalProjection
        (chartInverseTangentCoordinates G C (surfaceAmbientTangentLift G q))) q₀ :=
    normalProjection.contDiff.contDiffAt.comp_contMDiffAt hcoord
  apply (Bundle.contMDiffAt_totalSpace (IB := 𝓡 2) (IM := IP)
    (n := ∞) (f := actualSurfaceTangentQuotientTotal G) (x₀ := q₀)).mpr
  refine ⟨hproj.contMDiffAt, hn.congr_of_eventuallyEq ?_⟩
  filter_upwards [hbase.continuous.continuousAt (C.chart.open_target.mem_nhds hp)]
    with q hq
  change (actualNormalTrivialization G p₀
      (TotalSpace.mk' (Model 2) q.proj ((actualSurfaceTangentRange G q.proj).mkQ q.snd))).2 =
    normalProjection (chartInverseTangentCoordinates G C (surfaceAmbientTangentLift G q))
  rw [actualNormalTrivialization_actual_quotient G p₀ q.proj hq,
    chartNormalQuotientEquiv_symm_mkQ G C q.proj hq,
    chartDifferentialEquiv_symm_inverseDerivative G C q.proj hq]
  rfl

theorem actualSurfaceTangentQuotientTotal_continuous (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    Continuous (actualSurfaceTangentQuotientTotal G) := by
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
  exact (actualSurfaceTangentQuotientTotal_contMDiff G).continuous

end KnotHolonomy.ContractRevision20261026.NativeActualNormalQuotientProjection
end

/-!
The actual original end quotient parameter and its exact value under the
SAME constructed relative-lift normal map F_L. The surface point is the
literal original outerSurfaceEnd or innerSurfaceEnd at (c,t); it is not a
newly selected preimage of an ambient point. Its ambient image is identified
by the original surfaceMap_outerEnd/surfaceMap_innerEnd theorems.

The quotient vector is the class of the original tube normal velocity.
The actual relative lift recovers that velocity on the original closed end.
An explicitly displayed equality of original base points then gives equality
of the complete dependent tangent-bundle parameters. The existing actual
end-flow theorem consequently supplies both true-domain membership and the
literal original tube value for all original nonnegative EndTime, including
zero, throughout the full original open normal radius.

No new flow, radius, time, normal metric, preferred representative, or end
agreement premise is introduced. Whole-seam smoothness of this end parameter,
local invertibility at nonzero end parameters including time zero, and an
injective neighborhood retaining the entire prescribed end sets remain
subsequent obligations. This file does not assert those conclusions.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport
open KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow
open KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement

variable {K : Representative} {d : ImmersedDisk K}

/-- Exactly the original surface end constructors, at the original circle
point and original nonnegative time. -/
def originalEndSurfacePoint (d : ImmersedDisk K) : Bool → Circle → EndTime → Surface d
  | false, c, t => innerSurfaceEnd d (c, t)
  | true, c, t => outerSurfaceEnd d (c, t)

theorem originalEndSurfacePoint_surfaceMap (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : EndTime) :
    surfaceMap d (originalEndSurfacePoint d side c t) =
      originalEndWithZero d side (endKnot (K := K) side c, t) := by
  cases side with
  | false => exact surfaceMap_innerEnd d (c, t)
  | true => exact surfaceMap_outerEnd d (c, t)

theorem originalEndSurfacePoint_mem_closed (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : EndTime) :
    surfaceMap d (originalEndSurfacePoint d side c t) ∈ actualClosedEndTube d side := by
  rw [originalEndSurfacePoint_surfaceMap]
  exact actualClosedEndTube_zero_mem d side c t

/-- The base-point identification used below is the original surface image
identity followed by the already proved original radial-curve zero identity. -/
theorem originalEndSurfacePoint_radial_zero (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) :
    surfaceMap d (originalEndSurfacePoint d side c t) = endRadialCurve d side c t v 0 :=
  (originalEndSurfacePoint_surfaceMap d side c t).trans
    (endRadialCurve_zero d side c t v).symm

/-- The two prior sources display the same inverse whole-tube derivative
applied to the same pure original normal vector. This equality is explicit. -/
theorem wholeSeamNormalVelocity_eq_endRadialVector (G : Geometry d) (side : Bool)
    (x : Ambient d) (v : N2) :
    letI := G.ambientCharts
    wholeSeamNormalVelocity G side x v = endRadialVector G side v x := by
  letI := G.ambientCharts
  rfl

/-- The actual original quotient class of the actual original tube velocity,
in the fiber over the literal original surface endpoint. -/
def originalEndQuotientVector (G : Geometry d) (side : Bool) (c : Circle)
    (t : EndTime) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalQuotient G (originalEndSurfacePoint d side c t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualSurfaceTangentRange G (originalEndSurfacePoint d side c t)).mkQ
    (wholeSeamNormalVelocity G side (surfaceMap d (originalEndSurfacePoint d side c t)) v)

/-- The actual normal total-space end parameter. No quotient norm is used
to alter the geometric radius condition on the original vector v. -/
def originalEndQuotientParameter (G : Geometry d) (side : Bool) (c : Circle)
    (t : EndTime) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact TotalSpace.mk' (Model 2) (originalEndSurfacePoint d side c t)
    (originalEndQuotientVector G side c t v)

theorem originalEndQuotientParameter_proj (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (originalEndQuotientParameter G side c t v).proj = originalEndSurfacePoint d side c t := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rfl

theorem originalEndQuotientParameter_zero (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    originalEndQuotientParameter G side c t (0 : N2) =
      zeroSection (Model 2) (ActualNormalQuotient G) (originalEndSurfacePoint d side c t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2)
    (originalEndSurfacePoint d side c t)
    ((actualSurfaceTangentRange G (originalEndSurfacePoint d side c t)).mkQ
      (wholeSeamNormalVelocity G side (surfaceMap d (originalEndSurfacePoint d side c t)) 0)) =
      TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2)
        (originalEndSurfacePoint d side c t) 0
  rw [map_zero, map_zero]

/-- The constructed relative lift recovers the actual original velocity.
Its hypothesis is supplied by the proved original endpoint membership. -/
theorem originalEndQuotientVector_relativeLift (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeQuotientLift G (originalEndSurfacePoint d side c t)
      (originalEndQuotientVector G side c t v) =
        wholeSeamNormalVelocity G side (surfaceMap d (originalEndSurfacePoint d side c t)) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact actualRelativeQuotientLift_original_velocity G side
    (originalEndSurfacePoint d side c t) (originalEndSurfacePoint_mem_closed d side c t) v

/-- Equality of the complete dependent tangent parameters. The only base
transport is congruence of the displayed dependent total-space family along
the explicit original surface/radial base equality; no point is replaced. -/
theorem originalEndQuotientParameter_lift (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeQuotientLiftTotal G (originalEndQuotientParameter G side c t v) =
      endRadialTangentParameter G side c t v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change TotalSpace.mk' (Model 4) (surfaceMap d (originalEndSurfacePoint d side c t))
    (actualRelativeQuotientLift G (originalEndSurfacePoint d side c t)
      (originalEndQuotientVector G side c t v)) = endRadialTangentParameter G side c t v
  rw [originalEndQuotientVector_relativeLift, wholeSeamNormalVelocity_eq_endRadialVector]
  exact congrArg
    (fun x : Ambient d => TotalSpace.mk' (Model 4) x (endRadialVector G side v x))
    (originalEndSurfacePoint_radial_zero d side c t v)

/-- The SAME F_L is defined and equals the literal original tube map at
every original end parameter with full original open normal radius, for
every original nonnegative time including zero, and both original sides. -/
theorem relativeLiftNormalMap_originalEnd (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {s : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) s) => s) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    originalEndQuotientParameter G side c t v ∈ relativeLiftNormalDomain G ∧
      relativeLiftNormalMap G (originalEndQuotientParameter G side c t v) =
        originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {s : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) s) => s) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hflow := timeOne_eq_originalEndTube G side c t v hv
  constructor
  · change actualRelativeQuotientLiftTotal G (originalEndQuotientParameter G side c t v) ∈
      transportTimeOneDomain (actualRelativeEndTransport G)
    rw [originalEndQuotientParameter_lift]
    exact hflow.1
  · change transportTimeOneMap (actualRelativeEndTransport G)
      (actualRelativeQuotientLiftTotal G (originalEndQuotientParameter G side c t v)) = _
    rw [originalEndQuotientParameter_lift]
    exact hflow.2

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
end

/-!
Actual joint regularity of the ORIGINAL end quotient parameter, through a
smooth extension on the ORIGINAL whole seam. The base is the literal original
surface seam, with its existing smoothness from G. Its image and its agreement
with the literal original surface end at nonnegative time, INCLUDING zero,
are proved from the original collar/adjunction identities and original
surface embedding. No new surface preimage is chosen.

The tangent vector is the original whole-tube normal velocity. Its joint
total-space smoothness comes from the actual tangent map of the original
tube. The proven joint quotient projection then supplies smoothness into the
SAME original normal total topology. Fiberwise CLM regularity is not used
as a replacement for either of these joint regularity steps.

All original normal vectors and all original whole-seam times are retained.
On original EndTime this is exactly the frozen originalEndQuotientParameter,
with no radius, time, sign, metric or positive-convention change. End IFT,
relative injective shrinking and complete original contracts remain separate.
Candidate source: no native execution or adoption is claimed.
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
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualNormalQuotientProjection

attribute [local instance] Complex.finrank_real_complex_fact


namespace KnotHolonomy.ContractRevision20261026.NativeActualNormalEndParameterRegularity

variable {K : Representative} {d : ImmersedDisk K}

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "IP" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 4))

/-- The literal original surface seam maps to the literal original ambient
seam of the original knot, on both compact and nonnegative branches. -/
theorem originalSurfaceSeam_surfaceMap (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : SeamTime d) :
    surfaceMap d (originalSurfaceSeam (d := d) side (c, t)) =
      originalSeamMap d side (endKnot (K := K) side c, t) := by
  cases side with
  | false =>
      change surfaceMap d (innerSurfaceSeam d (c, t)) =
        innerSeam d (unknotRepresentative c, t)
      unfold innerSurfaceSeam innerSeam
      dsimp only
      split_ifs with ht
      · rw [surfaceMap_core]
        exact congrArg (ambientCore d)
          (globalProperTransform_inner_collar d (c, compactSeamTime d t ht))
      · exact surfaceMap_innerEnd d _
  | true =>
      change surfaceMap d (outerSurfaceSeam d (c, t)) = outerSeam d (K c, t)
      unfold outerSurfaceSeam outerSeam
      dsimp only
      split_ifs with ht
      · rw [surfaceMap_core]
        exact congrArg (ambientCore d)
          (globalProperTransform_outer_collar d (c, compactSeamTime d t ht))
      · exact surfaceMap_outerEnd d _

/-- Equality to the SAME original surface endpoint, including time zero.
The ambient nonnegative-seam identity already contains the actual quotient
boundary identification; injectivity of the original surface map reflects it. -/
theorem originalSurfaceSeam_nonnegative_time (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) :
    originalSurfaceSeam (d := d) side (c, seamTimeOfEndTime d t) =
      originalEndSurfacePoint d side c t := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  apply G.surfaceEmbedding.isEmbedding.injective
  rw [originalSurfaceSeam_surfaceMap,
    originalSeamMap_nonnegative_time d side ((endKnot (K := K) side c), t),
    originalEndSurfacePoint_surfaceMap]

/-- Every original surface seam point lies in the actual whole-tube target.
The proof uses the original zero normal coordinate for every SeamTime. -/
theorem originalSurfaceSeam_mem_wholeSeamTubeTarget (G : Geometry d) (side : Bool)
    (c : Circle) (t : SeamTime d) :
    surfaceMap d (originalSurfaceSeam (d := d) side (c, t)) ∈
      (wholeSeamTubeHomeomorph G side).target := by
  have hz : (((c, (0 : N2)), t) : Source × SeamTime d) ∈
      (wholeSeamTubeHomeomorph G side).source := by
    rw [wholeSeamTubeHomeomorph_source]
    refine ⟨?_, mem_univ _⟩
    change ‖(0 : N2)‖ < extendedRadius (endKnot (K := K) side)
    simpa only [norm_zero] using extendedRadius_pos (endKnot (K := K) side)
  have ht := (wholeSeamTubeHomeomorph G side).map_source hz
  change wholeSeamTubeMap d side ((c, (0 : N2)), t) ∈
    (wholeSeamTubeHomeomorph G side).target at ht
  rw [originalSurfaceSeam_surfaceMap]
  change originalSeamMap d side (endKnot (K := K) side c, t) ∈ _
  change originalSeamMap d side (tubeMap (endKnot (K := K) side) (c, 0), t) ∈ _ at ht
  simpa only [tubeMap_zero] using ht

/-- Literal original whole-seam velocity, in the ORIGINAL ambient tangent
pullback over the ORIGINAL surface seam point. -/
def wholeSeamNormalPullbackParameter (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Source × SeamTime d → TotalSpace (Model 4) (ActualSurfaceAmbientTangent G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun z => TotalSpace.mk' (E := ActualSurfaceAmbientTangent G) (Model 4)
    (originalSurfaceSeam (d := d) side (z.1.1, z.2))
    (wholeSeamNormalVelocity G side
      (surfaceMap d (originalSurfaceSeam (d := d) side (z.1.1, z.2))) z.1.2)

/-- Joint total-space smoothness uses the actual whole-tube tangent map,
the already smooth original surface seam, and the standard original pullback
trivializations. No fiberwise smoothness assumption is substituted. -/
theorem wholeSeamNormalPullbackParameter_contMDiff (G : Geometry d) (side : Bool) :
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
    ContMDiff wholeSeamTubeModel IP ∞ (wholeSeamNormalPullbackParameter G side) := by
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
  let p : Source × SeamTime d → Surface d :=
    fun z => originalSurfaceSeam (d := d) side (z.1.1, z.2)
  have hp : ContMDiff wholeSeamTubeModel (𝓡 2) ∞ p :=
    (originalSurfaceSeam_smooth G side).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have ha : ContMDiff wholeSeamTubeModel (𝓡 4) ∞
      (fun z => surfaceMap d (p z)) := G.surfaceEmbedding.isImmersion.contMDiff.comp hp
  let pairMap : Source × SeamTime d → Ambient d × N2 :=
    fun z => (surfaceMap d (p z), z.1.2)
  have hpair : ContMDiff wholeSeamTubeModel ((𝓡 4).prod 𝓘(ℝ, N2)) ∞ pairMap :=
    ha.prodMk (contMDiff_snd.comp contMDiff_fst)
  have hmaps : MapsTo pairMap univ
      ((wholeSeamTubeHomeomorph G side).target ×ˢ (univ : Set N2)) := by
    intro z hz
    exact ⟨originalSurfaceSeam_mem_wholeSeamTubeTarget G side z.1.1 z.2, mem_univ _⟩
  have hcomp : ContMDiffOn wholeSeamTubeModel (𝓡 4).tangent ∞
      (wholeSeamNormalVelocityTotal G side ∘ pairMap) univ :=
    (wholeSeamNormalVelocityTotal_contMDiffOn G side).comp hpair.contMDiffOn hmaps
  let ambientParameter : Source × SeamTime d → TangentBundle (𝓡 4) (Ambient d) :=
    fun z => TotalSpace.mk' (Model 4) (surfaceMap d (p z))
      (wholeSeamNormalVelocity G side (surfaceMap d (p z)) z.1.2)
  have hambient : ContMDiff wholeSeamTubeModel (𝓡 4).tangent ∞ ambientParameter := by
    rw [← contMDiffOn_univ]
    refine hcomp.congr ?_
    intro z hz
    exact (wholeSeamNormalVelocityTotal_apply G side (surfaceMap d (p z))
      (originalSurfaceSeam_mem_wholeSeamTubeTarget G side z.1.1 z.2) z.1.2).symm
  intro z₀
  have hc := ((Bundle.contMDiffAt_totalSpace (IB := 𝓡 4) (IM := wholeSeamTubeModel)
    (n := ∞) (f := ambientParameter) (x₀ := z₀)).mp hambient.contMDiffAt).2
  apply (Bundle.contMDiffAt_totalSpace (IB := 𝓡 2) (IM := wholeSeamTubeModel)
    (n := ∞) (f := wholeSeamNormalPullbackParameter G side) (x₀ := z₀)).mpr
  refine ⟨hp.contMDiffAt, ?_⟩
  change ContMDiffAt wholeSeamTubeModel 𝓘(ℝ, Model 4) ∞
    (fun z : Source × SeamTime d =>
      (trivializationAt (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _)
        (surfaceMap d (p z₀)) (ambientParameter z)).2) z₀
  exact hc

/-- The concrete smooth whole-seam extension of the SAME original quotient
parameter. Its domain is the complete original Source × SeamTime d. -/
def wholeSeamQuotientParameter (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Source × SeamTime d → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact actualSurfaceTangentQuotientTotal G ∘ wholeSeamNormalPullbackParameter G side

theorem wholeSeamQuotientParameter_apply (G : Geometry d) (side : Bool)
    (z : Source × SeamTime d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    wholeSeamQuotientParameter G side z =
      TotalSpace.mk' (Model 2) (originalSurfaceSeam (d := d) side (z.1.1, z.2))
        ((actualSurfaceTangentRange G (originalSurfaceSeam (d := d) side (z.1.1, z.2))).mkQ
          (wholeSeamNormalVelocity G side
            (surfaceMap d (originalSurfaceSeam (d := d) side (z.1.1, z.2))) z.1.2)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rfl

theorem wholeSeamQuotientParameter_contMDiff (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff wholeSeamTubeModel IN ∞ (wholeSeamQuotientParameter G side) := by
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
  exact (actualSurfaceTangentQuotientTotal_contMDiff G).comp
    (wholeSeamNormalPullbackParameter_contMDiff G side)

/-- Exact equality with the frozen original parameter at every original
nonnegative time, INCLUDING zero, for every original normal vector. -/
theorem wholeSeamQuotientParameter_originalEnd (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    wholeSeamQuotientParameter G side ((c, v), seamTimeOfEndTime d t) =
      originalEndQuotientParameter G side c t v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact congrArg
    (fun p : Surface d => TotalSpace.mk' (Model 2) p
      ((actualSurfaceTangentRange G p).mkQ
        (wholeSeamNormalVelocity G side (surfaceMap d p) v)))
    (originalSurfaceSeam_nonnegative_time G side c t)

/-- The literal inclusion of the original nonnegative time into the original
open seam, with exactly the same real value. -/
theorem seamTimeOfEndTime_continuous (d : ImmersedDisk K) :
    Continuous (seamTimeOfEndTime d) :=
  continuous_subtype_val.subtype_mk _

/-- Joint continuity of the SAME frozen original end quotient parameter in
circle, original vector, and original EndTime, including the zero seam. It is
the exact restriction of the proven smooth original whole-seam extension. -/
theorem originalEndQuotientParameter_continuous (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    Continuous (fun z : Source × EndTime =>
      originalEndQuotientParameter G side z.1.1 z.2 z.1.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hi : Continuous (fun z : Source × EndTime => (z.1, seamTimeOfEndTime d z.2)) :=
    continuous_fst.prodMk ((seamTimeOfEndTime_continuous d).comp continuous_snd)
  have h := (wholeSeamQuotientParameter_contMDiff G side).continuous.comp hi
  have he : (wholeSeamQuotientParameter G side ∘
      (fun z : Source × EndTime => (z.1, seamTimeOfEndTime d z.2))) =
      (fun z : Source × EndTime => originalEndQuotientParameter G side z.1.1 z.2 z.1.2) := by
    funext z
    exact wholeSeamQuotientParameter_originalEnd G side z.1.1 z.2 z.1.2
  rwa [he] at h

end KnotHolonomy.ContractRevision20261026.NativeActualNormalEndParameterRegularity
end
