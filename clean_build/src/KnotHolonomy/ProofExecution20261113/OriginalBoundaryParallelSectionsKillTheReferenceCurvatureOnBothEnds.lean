import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureAndASDGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Bundle
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryParallelSectionsKillTheReferenceCurvatureOnBothEnds

universe u

open private originalFiberSmooth globalize_original_section
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_test_through
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private smooth_open_immersion_inverse open_immersion_has_invertible_differential
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private abbrev EndDomain := UnitS3 × Completion.PositiveTime

private def spatialPoint {K : Representative} (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) (p : EndDomain) :
    Complement (ASDGeometry.endKnot (K := K) side) := by
  classical
  exact if h : p.1 ∉ range (ASDGeometry.endKnot (K := K) side) then ⟨p.1, h⟩ else a

private theorem spatialPoint_contMDiffAt {K : Representative} (side : Bool)
    (a : Complement (ASDGeometry.endKnot (K := K) side)) (p : EndDomain)
    (hp : p.1 ∉ range (ASDGeometry.endKnot (K := K) side)) :
    ContMDiffAt Completion.ambientEndModel (𝓡 3) ∞ (spatialPoint side a) p := by
  have hW : IsOpen (range (ASDGeometry.endKnot (K := K) side))ᶜ :=
    (image_isClosed (ASDGeometry.endKnot (K := K) side)).isOpen_compl
  have hEq : ((Subtype.val : Complement (ASDGeometry.endKnot (K := K) side) → UnitS3)
      ∘ spatialPoint side a) =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hW.mem_nhds hp)] with y hy
    change y.1 ∉ range (ASDGeometry.endKnot (K := K) side) at hy
    simp [spatialPoint, hy]
  apply (ContMDiffAt.subtypeVal_comp_iff (complementOpen (ASDGeometry.endKnot (K := K) side))
    (spatialPoint side a) p).mp
  exact contMDiff_fst.contMDiffAt.congr_of_eventuallyEq hEq

private theorem end_spatial_derivative
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (side : Bool) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) :
    mfderiv Completion.ambientEndModel (𝓡 3) (spatialPoint side
      (ASDGeometry.endBoundaryPoint G side p hp)) p v =
      ASDGeometry.endSpatialVector G side p hp v := by
  let B := ASDGeometry.endKnot (K := K) side
  let a := ASDGeometry.endBoundaryPoint G side p hp
  let proj := spatialPoint side a
  let inc : Complement B → UnitS3 := Subtype.val
  have hproj : proj p = a := by
    apply Subtype.ext
    change ((spatialPoint side a p : UnitS3)) = p.1
    unfold spatialPoint
    have ha : p.1 ∉ range (ASDGeometry.endKnot (K := K) side) := a.property
    rw [dite_eq_left ha]
  have hW := (image_isClosed B).isOpen_compl
  have hh : inc ∘ proj =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hW.mem_nhds a.property)] with x hx
    change x.1 ∉ range (ASDGeometry.endKnot (K := K) side) at hx
    change ((spatialPoint side a x : UnitS3)) = x.1
    unfold spatialPoint
    rw [dite_eq_left hx]
  have hImm₀ : IsImmersionAtOfComplement PUnit.{1} (𝓡 3) (𝓡 3) ∞ inc a :=
    IsImmersionAtOfComplement.of_opens (complementOpen B) a
  have hImm := hImm₀.isImmersionAt
  have hInv := open_immersion_has_invertible_differential inc
    hW.isOpenEmbedding_subtypeVal a hImm
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc a :=
    (hImm.contMDiffAt).mdifferentiableAt (by simp)
  have hv := mfderiv_comp_apply_of_eq (x := p) (y := a) hInc
    ((spatialPoint_contMDiffAt side a p a.property).mdifferentiableAt (by simp)) hproj v
  rw [hh.mfderiv_eq, mfderiv_fst] at hv
  change v.1 = mfderiv (𝓡 3) (𝓡 3) inc a
    (mfderiv Completion.ambientEndModel (𝓡 3) proj p v) at hv
  exact (hInv.inverse_apply_eq.mpr hv).symm

/-- Actual local parallel sections spanning the original fiber force the same Cartan tensor to vanish. -/
private theorem curvature_zero_of_local_parallel_sections
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (A : E.NativeConnection) (F : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.CurvatureRepresents E A F) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G),
      (∀ w : E.Fiber q, ∃ s : ASDAdjoint.OriginalSection E,
        ASDAdjoint.SmoothOriginalSection E s ∧ s q = w ∧
          ∀ᶠ x in 𝓝 q, A s x = 0) →
      F q = 0 := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q hSpan
  apply ContinuousAlternatingMap.ext
  intro v
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨X, hX, hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 0)
  obtain ⟨Y, hY, hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 1)
  obtain ⟨s, hs, hsq, hPar⟩ := hSpan w
  have hIter (Z : ASDConfiguration.VectorField (G := G)) :
      A (fun p => A s p (Z p)) q = 0 := by
    let t : ASDAdjoint.OriginalSection E := fun p => A s p (Z p)
    have hZero : ∀ᶠ p in 𝓝 q, t p = 0 := by
      filter_upwards [hPar] with p hp
      exact congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] E.Fiber p => L (Z p)) hp
    have hD0 := Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := SU2Model)
      (E := E.Fiber) (n := ∞) ℝ (x := q)
    have hDt : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p,t p⟩ : TotalSpace SU2Model E.Fiber)) q := by
      apply hD0.congr_of_eventuallyEq
      filter_upwards [hZero] with p hp
      simp [Bundle.zeroSection, hp]
    calc
      A t q = A 0 q := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hDt.mdifferentiableAt (by simp)) (hD0.mdifferentiableAt (by simp)) Filter.univ_mem hZero
      _ = 0 := by rw [A.zero]; rfl
  have hC := hF X Y s hX hY hs q
  unfold ASDClosedGraph.nativeCurvatureAction at hC
  rw [hIter X, hIter Y, hPar.self_of_nhds, hXq, hYq, hsq] at hC
  have hv : ![v 0,v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at hC
  simpa [ASDAdjoint.AdjointFiber.toEnd, ASDAdjoint.FrobeniusEnd.toEnd] using hC.symm

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open scoped Matrix Matrix.Norms.Elementwise

private def fundamentalToModel : FundamentalFiber →L[ℝ] SU2Model :=
  (WithLp.linearEquiv 2 ℝ FundamentalFiber).symm.toLinearMap.toContinuousLinearMap

private theorem product_end_off_axis {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (side : Bool) (p : EndDomain) :
    ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) ↔
    p.1 ∉ range (ASDGeometry.endKnot (K := K) side) := by
  have h : ASDGeometry.openEndMap (d := d) side ⁻¹' range (Completion.surfaceMap d) =
      {x | x.1 ∈ range (ASDGeometry.endKnot (K := K) side)} := by
    cases side
    · simpa [ASDGeometry.openEndMap, ASDGeometry.endKnot] using G.innerOpenEnd_surface_preimage
    · simpa [ASDGeometry.openEndMap, ASDGeometry.endKnot] using G.outerOpenEnd_surface_preimage
  change p ∉ ASDGeometry.openEndMap (d := d) side ⁻¹' range (Completion.surfaceMap d) ↔ _
  rw [h]
  rfl

/-- On the physical open ends, parallel sections through each prescribed
fiber value test every entry of the original Cartan curvature. -/
theorem boundary_parallel_sections_kill_the_reference_curvature_on_both_ends :
∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E),
    (∀ b, IsFlat (B b)) → ASDReference.EndReferenceCondition E B A →
    ∀ F : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → F (ASDGeometry.endPoint G side p hp) = 0 := by
  intro K d G E B A hB hEnds F hF side p hp ht
  -- Use the original end framing and its pullback on the punctured manifold.
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := E.fiberBundle
  let _ := E.realVectorBundle
  let _ := originalFiberSmooth E
  classical
  let f := ASDGeometry.openEndMap (d := d) side
  let q := ASDGeometry.endPoint G side p hp
  let a := ASDGeometry.endBoundaryPoint G side p hp
  let e := if side then E.outer else E.inner
  let ep := e.pullback (FramedLine.complementInclusion G)
  have hMem : MemTrivializationAtlas e := by dsimp only [e]; split <;> infer_instance
  let _ : MemTrivializationAtlas ep := ⟨⟨e, hMem, rfl⟩⟩
  have hLin : e.IsLinear ℂ := by dsimp only [e]; split <;> infer_instance
  let _ := hLin
  have hOpen : Topology.IsOpenEmbedding f := by
    cases side
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hImm : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ f := by
    cases side
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  have hBase (z : EndDomain) : f z ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨(z.1,Completion.positiveTimeToEndTime z.2),rfl⟩
    · exact E.outer_end ⟨(z.1,Completion.positiveTimeToEndTime z.2),rfl⟩
  have hCoords (x : ASDGeometry.Complement G) (w : E.Fiber x) :
      ASDReference.endCoefficient E side x w = (e ⟨x.val,w⟩).2 := by
    cases side <;> rfl
  have hFlat : ∀ z, complementCurvature (ASDGeometry.endKnot (K := K) side) (B side).val z = 0 := by
    intro z
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact hB side z u v
  obtain ⟨U,ha,_,g,hg,hPDE⟩ :=
    exists_complement_parallel_frame_patch _ (B side).val (B side).property.1
      (B side).property.2 hFlat a
  let proj := spatialPoint side a
  have hproja : proj p = a := by
    apply Subtype.ext
    change ((spatialPoint side a p : UnitS3)) = p.1
    unfold spatialPoint
    have hn : p.1 ∉ range (ASDGeometry.endKnot (K := K) side) := a.property
    rw [dite_eq_left hn]
  let W : Set EndDomain :=
    {z | 1 < z.2.val} ∩ ((range (ASDGeometry.endKnot (K := K) side))ᶜ ×ˢ univ) ∩ proj ⁻¹' (U : Set _)
  have hmW : W ∈ 𝓝 p := by
    have hpSmooth := spatialPoint_contMDiffAt side a p a.property
    have hpU : proj p ∈ U := by rwa [hproja]
    exact inter_mem (inter_mem ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).mem_nhds ht)
      (((image_isClosed _).isOpen_compl.prod isOpen_univ).mem_nhds
        ⟨a.property, mem_univ _⟩)) (hpSmooth.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hpU))
  obtain ⟨j,hj,hLeft,hRight,hJLoc⟩ := smooth_open_immersion_inverse f hOpen p (hImm.isImmersionAt p)
  have hJp : j q.val = p := hLeft.self_of_nhds
  have hLocal : ∀ᶠ x in 𝓝 q, ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ (j ∘ Subtype.val) x ∧
      j x.val ∈ W ∧ f (j x.val) = x.val := by
    have hincl : Continuous (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) := continuous_subtype_val
    have hPull : Filter.Tendsto (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) (𝓝 q) (𝓝 (f p)) :=
      hincl.continuousAt
    have hJq : ContinuousAt (j ∘ Subtype.val : ASDGeometry.Complement G → EndDomain) q := by
      have hJ : ContinuousAt j q.val := hj.continuousAt
      exact hJ.comp hincl.continuousAt
    have hn := hJq.preimage_mem_nhds (t := W) (by change W ∈ 𝓝 (j q.val); rwa [hJp])
    filter_upwards [hPull.eventually hJLoc, hPull.eventually hRight,hn] with x hJ hR hW
    exact ⟨hJ.comp x contMDiff_subtype_val.contMDiffAt,hW,hR⟩
  apply curvature_zero_of_local_parallel_sections E A.val.val F hF q
  intro w
  let c : SU2Model := ASDReference.endCoefficient E side q w
  let v : FundamentalFiber := ↑((g a)⁻¹) *ᵥ WithLp.ofLp c
  let L : Matrix2 →L[ℝ] SU2Model := fundamentalToModel.comp (matrixFundamentalAction.flip v)
  let k : EndDomain → SU2Model := fun z => L (g (proj z) : Matrix2)
  have hK (z : EndDomain) (hz : z ∈ W) :
      ContMDiffAt Completion.ambientEndModel 𝓘(ℝ, SU2Model) ∞ k z := by
    exact L.contDiff.contMDiff.contMDiffAt.comp z
      (((hg _ hz.2).contMDiffAt (U.isOpen.mem_nhds hz.2)).comp z
        (spatialPoint_contMDiffAt side a z hz.1.2.1))
  let σ : ASDAdjoint.OriginalSection E := fun x => ep.symm x (k (j x.val))
  have hσLoc : ∀ᶠ x in 𝓝 q, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model E.Fiber)) x := by
    filter_upwards [hLocal] with x hx
    have hEx : x.val ∈ e.baseSet := hx.2.2 ▸ hBase _
    have hEx' : x ∈ ep.baseSet := hEx
    apply (ep.contMDiffAt_section_iff (IB := 𝓡 4) hEx').mpr
    apply ((hK _ hx.2.1).comp x hx.1).congr_of_eventuallyEq
    filter_upwards [ep.open_baseSet.mem_nhds hEx'] with y hy
    exact congrArg Prod.snd (ep.apply_mk_symm hy (k (j y.val)))
  obtain ⟨V,hV,hVo,hVq⟩ := eventually_nhds_iff.mp hσLoc
  obtain ⟨s,hs,hS⟩ := globalize_original_section E V hVo σ (fun x hx => (hV x hx).contMDiffWithinAt) q hVq
  have hInject (z : EndDomain) (hz : f z ∉ range (Completion.surfaceMap d)) :
      Function.Injective (ASDReference.endCoefficient E side (ASDGeometry.endPoint G side z hz)) := by
    intro x y hxy
    apply (e.continuousLinearEquivAt ℂ (f z) (hBase z)).injective
    rw [hCoords,hCoords] at hxy
    exact hxy
  have hModel : k p = c := by
    change WithLp.toLp 2 ((g (proj p) : Matrix2) *ᵥ ((↑((g a)⁻¹) : Matrix2) *ᵥ WithLp.ofLp c)) = c
    rw [hproja, Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel]
    simp
  refine ⟨s,hs,?_,?_⟩
  · apply hInject p hp
    rw [hS.self_of_nhds, hCoords]
    change (ep ⟨q,ep.symm q (k (j q.val))⟩).2 = c
    have hq' : q ∈ ep.baseSet := hBase p
    rw [show (ep ⟨q,ep.symm q (k (j q.val))⟩).2 = k (j q.val) from
      congrArg Prod.snd (ep.apply_mk_symm hq' (k (j q.val))),hJp,hModel]
  · obtain ⟨N,hN,hNo,hNq⟩ := eventually_nhds_iff.mp (hLocal.and hS)
    filter_upwards [hNo.mem_nhds hNq] with x hx
    let z := j x.val
    have hzW : z ∈ W := (hN x hx).1.2.1
    have hfx : f z = x.val := (hN x hx).1.2.2
    have hz : f z ∉ range (Completion.surfaceMap d) :=
      (product_end_off_axis G side z).2 hzW.1.2.1
    have hzx : ASDGeometry.endPoint G side z hz = x := Subtype.ext hfx
    apply ContinuousLinearMap.ext
    intro u
    let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
    have hIncImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 4) (𝓡 4) ∞ inc x :=
      IsImmersionAtOfComplement.of_opens G.complementOpen x
    have hInc : (mfderiv (𝓡 4) (𝓡 4) inc x).IsInvertible :=
      open_immersion_has_invertible_differential inc
        G.complementOpen.isOpen.isOpenEmbedding_subtypeVal x hIncImm.isImmersionAt
    have hFD : (mfderiv Completion.ambientEndModel (𝓡 4) f z).IsInvertible :=
      open_immersion_has_invertible_differential f hOpen z (hImm.isImmersionAt z)
    let t := (mfderiv Completion.ambientEndModel (𝓡 4) f z).inverse
      (mfderiv (𝓡 4) (𝓡 4) inc x u)
    have hPullback : (ASDGeometry.endVector G side z hz t : Model 4) = (u : Model 4) := by
      have hFt : mfderiv Completion.ambientEndModel (𝓡 4) f z t = mfderiv (𝓡 4) (𝓡 4) inc x u := by
        exact (hFD.inverse_apply_eq.mp rfl).symm
      have hD : @Eq (Model 4 →L[ℝ] Model 4)
          (mfderiv (𝓡 4) (𝓡 4) inc (ASDGeometry.endPoint G side z hz))
          (mfderiv (𝓡 4) (𝓡 4) inc x) := mfderiv_congr_point hzx
      change (mfderiv (𝓡 4) (𝓡 4) inc (ASDGeometry.endPoint G side z hz)).inverse
        (mfderiv Completion.ambientEndModel (𝓡 4) f z t) = u
      rw [hD,hFt]
      exact hInc.inverse_apply_self u
    let l : EndDomain → ASDGeometry.Complement G := fun y =>
      if hy : f y ∉ range (Completion.surfaceMap d) then ASDGeometry.endPoint G side y hy else x
    have hOff : IsOpen (f ⁻¹' (range (Completion.surfaceMap d))ᶜ) := G.surfaceClosed.isOpen_compl.preimage
      hOpen.continuous
    have hlz : l z = x := (dite_eq_left hz).trans hzx
    have hle : (inc ∘ l) =ᶠ[𝓝 z] f := by
      filter_upwards [hOff.mem_nhds hz] with y hy
      change f y ∉ range (Completion.surfaceMap d) at hy
      exact congrArg Subtype.val (show l y = ASDGeometry.endPoint G side y hy from dite_eq_left hy)
    have hl : ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ l z := by
      apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen l z).mp
      exact (hImm.isImmersionAt z).contMDiffAt.congr_of_eventuallyEq hle
    have hGerm : ASDReference.endSection E side s =ᶠ[𝓝 z] k := by
      filter_upwards [hOff.mem_nhds hz,
        hl.continuousAt.preimage_mem_nhds (by simpa only [hlz] using hNo.mem_nhds hx)] with y hy hyN
      change f y ∉ range (Completion.surfaceMap d) at hy
      have hN' := hN (l y) hyN
      have hy' : l y = ASDGeometry.endPoint G side y hy := dite_eq_left hy
      have hjy : j (l y).val = y := hOpen.injective (hN'.1.2.2.trans (congrArg Subtype.val hy'))
      have hRead : ASDReference.endSection E side s y =
          ASDReference.endCoefficient E side (ASDGeometry.endPoint G side y hy)
            (s (ASDGeometry.endPoint G side y hy)) := by
        unfold ASDReference.endSection
        rw [dite_eq_left hy]
      rw [hRead]
      rw [← hy', hN'.2, hCoords]
      change (ep ⟨l y,ep.symm (l y) (k (j (l y).val))⟩).2 = k y
      have hy'': l y ∈ ep.baseSet := by rw [hy']; exact hBase y
      rw [show (ep ⟨l y,ep.symm (l y) (k (j (l y).val))⟩).2 = k (j (l y).val) from
        congrArg Prod.snd (ep.apply_mk_symm hy'' (k (j (l y).val))), hjy]
    have hprojz : proj z = ASDGeometry.endBoundaryPoint G side z hz := by
      apply Subtype.ext
      change ((spatialPoint side a z : UnitS3)) = z.1
      unfold spatialPoint
      have hn : z.1 ∉ range (ASDGeometry.endKnot (K := K) side) := hzW.1.2.1
      rw [dite_eq_left hn]
    have hSpatial : mfderiv Completion.ambientEndModel (𝓡 3) proj z t =
        ASDGeometry.endSpatialVector G side z hz t := by
      have hEq : proj =ᶠ[𝓝 z] spatialPoint side (ASDGeometry.endBoundaryPoint G side z hz) := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          ((image_isClosed _).isOpen_compl.mem_nhds hzW.1.2.1)] with y hy
        change y.1 ∉ range (ASDGeometry.endKnot (K := K) side) at hy
        simp [proj,spatialPoint,hy]
      rw [hEq.mfderiv_eq]
      exact end_spatial_derivative side z hz t
    have hM : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2) (fun y => (g y : Matrix2)) (proj z) :=
      ((hg _ hzW.2).contMDiffAt (U.isOpen.mem_nhds hzW.2)).mdifferentiableAt (by simp)
    have hKL := clm_mvfderiv_comp Completion.ambientEndModel L
      (hM.comp z ((spatialPoint_contMDiffAt side a z hzW.1.2.1).mdifferentiableAt (by simp)))
    have hKD := DFunLike.congr_fun hKL t
    change mvfderiv Completion.ambientEndModel k z t =
      L (mvfderiv Completion.ambientEndModel ((fun y => (g y : Matrix2)) ∘ proj) z t) at hKD
    rw [mvfderiv_comp_apply z hM ((spatialPoint_contMDiffAt side a z hzW.1.2.1).mdifferentiableAt (by simp)),
      hSpatial, hPDE _ hzW.2, hprojz] at hKD
    have hEnd := hEnds side s hs z hzW.1.1 hz t
    rw [hGerm.self_of_nhds, mvfderiv_eq_of_eventuallyEq _ hGerm, hKD] at hEnd
    have hZero :
        ASDReference.endCoefficient E side (ASDGeometry.endPoint G side z hz)
          (A.val.val s (ASDGeometry.endPoint G side z hz) (ASDGeometry.endVector G side z hz t)) = 0 := by
      rw [hEnd]
      apply WithLp.ofLp_injective
      funext i
      change ((-((B side).val (ASDGeometry.endBoundaryPoint G side z hz)
          (ASDGeometry.endSpatialVector G side z hz t) * (g (ASDGeometry.endBoundaryPoint G side z hz) : Matrix2))) *ᵥ v) i +
        ((B side).val (ASDGeometry.endBoundaryPoint G side z hz) (ASDGeometry.endSpatialVector G side z hz t) *ᵥ
          ((g (proj z) : Matrix2) *ᵥ v)) i = 0
      let M := (B side).val (ASDGeometry.endBoundaryPoint G side z hz)
        (ASDGeometry.endSpatialVector G side z hz t)
      let Gz := (g (ASDGeometry.endBoundaryPoint G side z hz) : Matrix2)
      rw [hprojz]
      change ((-(M * Gz)) *ᵥ v) i + (M *ᵥ (Gz *ᵥ v)) i = 0
      rw [Matrix.neg_mulVec v (M * Gz), Matrix.mulVec_mulVec v M Gz]
      exact neg_add_cancel _
    have hEndZero : ASDReference.endCoefficient E side (ASDGeometry.endPoint G side z hz) 0 = 0 := by
      rw [hCoords]
      change (e ⟨f z, (0 : E.AmbientFiber (f z))⟩).2 = 0
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e (hBase z),map_zero]
    have hEval := hInject z hz (hZero.trans hEndZero.symm)
    have hTransport (x' y' : ASDGeometry.Complement G) (h : x' = y') (v : Model 4)
        (h0 : A.val.val s x' v = 0) : A.val.val s y' v = 0 := by
      cases h
      exact h0
    exact hTransport _ x hzx (u : Model 4) (by simpa only [hPullback] using hEval)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E),
    (∀ b, IsFlat (B b)) → ASDReference.EndReferenceCondition E B A →
    ∀ F : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      1 < p.2.val → F (ASDGeometry.endPoint G side p hp) = 0 := boundary_parallel_sections_kill_the_reference_curvature_on_both_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryParallelSectionsKillTheReferenceCurvatureOnBothEnds
