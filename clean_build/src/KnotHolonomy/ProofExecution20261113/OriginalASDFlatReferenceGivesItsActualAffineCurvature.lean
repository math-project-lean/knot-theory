import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureAndASDGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
universe u

set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Bundle

open private originalFiberSmooth smoothOriginalSection_surjective_at globalize_original_section actualFrame
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_test_through curvature_unique alternating₂ alternating₂_apply
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

open private coordinateConnection coordinateCurvature bilinearCurvature bilinearCurvature_apply coordinate_cartan_of_germs
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

section CompactBody
variable {K : Representative} (d : ImmersedDisk K)

private theorem ambient_boundary_is_covered (a : Completion.AmbientBoundary d) :
    a ∈ range (Completion.outerBoundary d) ∨ a ∈ range (Completion.innerBoundary d) := by
  have ha := a.property
  change a.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d) at ha
  rw [global_boundary_collar_ends d] at ha
  rcases ha with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨s, Subtype.ext hs⟩
  · exact Or.inr ⟨s, Subtype.ext hs⟩

private def endWindow : Set (UnitS3 × Completion.EndTime) :=
  univ ×ˢ {t | t.val ≤ 1}

private def boundedBody : Set (Completion.Ambient d) :=
  range (Completion.ambientCore d) ∪
    ((Completion.outerEnd d) '' endWindow ∪ (Completion.innerEndMap d) '' endWindow)

private theorem boundedBody_isCompact : IsCompact (boundedBody d) := by
  have hT : IsCompact ({t : Completion.EndTime | t.val ≤ 1} : Set Completion.EndTime) := by
    have h := (isClosed_Ici (a := (0 : ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      (K := Icc (0 : ℝ) 1) isCompact_Icc
    convert h using 1
    ext t
    exact ⟨fun ht => ⟨t.property, ht⟩, fun ht => ht.2⟩
  have hW : IsCompact endWindow := isCompact_univ.prod hT
  have hO : Continuous (Completion.outerBoundary d) := by
    apply Continuous.subtype_mk
    exact (globalOuterCollar_isOpenEmbedding d).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hI : Continuous (Completion.innerBoundary d) := by
    apply Continuous.subtype_mk
    exact (globalInnerCollar_isOpenEmbedding d).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hO' : Continuous (Completion.outerEnd d) :=
    (Completion.endMap_continuous _).comp ((hO.comp continuous_fst).prodMk continuous_snd)
  have hI' : Continuous (Completion.innerEndMap d) :=
    (Completion.endMap_continuous _).comp ((hI.comp continuous_fst).prodMk continuous_snd)
  exact (isCompact_range (Completion.core_continuous _)).union ((hW.image hO').union (hW.image hI'))

private theorem point_outside_boundedBody_on_long_end (q : Completion.Ambient d)
    (hq : q ∉ boundedBody d) :
    ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      1 < p.2.val ∧ ASDGeometry.openEndMap (d := d) side p = q := by
  revert hq
  refine Quotient.inductionOn q ?_
  rintro (m | ⟨a, t⟩) hq
  · exact False.elim (hq (Or.inl ⟨m, rfl⟩))
  · rcases ambient_boundary_is_covered d a with ⟨s, hs⟩ | ⟨s, hs⟩
    · subst a
      have hlarge : 1 < t.val := by
        apply lt_of_not_ge
        intro ht
        exact hq (Or.inr (Or.inl ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩))
      refine ⟨true, (s, ⟨t.val, lt_trans (by norm_num) hlarge⟩), hlarge, ?_⟩
      rfl
    · subst a
      have hlarge : 1 < t.val := by
        apply lt_of_not_ge
        intro ht
        exact hq (Or.inr (Or.inr ⟨(s, t), ⟨mem_univ _, ht⟩, rfl⟩))
      refine ⟨false, (s, ⟨t.val, lt_trans (by norm_num) hlarge⟩), hlarge, ?_⟩
      rfl

end CompactBody

open private smooth_open_immersion_inverse open_immersion_has_invertible_differential
  smooth_native_cover_read_is_actual_deck_equivariant
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

section PhysicalEnd
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement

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

set_option linter.style.haveILetI false in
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

end PhysicalEnd

set_option linter.style.haveILetI false in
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
  letI := G.ambientCharts
  letI := G.ambientManifold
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

section PhysicalParallelEnd
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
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

set_option linter.style.haveILetI false in
private theorem original_reference_vanishes_at_flat_ends
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E)
    (hB : ∀ b, IsFlat (B b)) (hEnds : ASDReference.EndReferenceCondition E B A)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
    ∀ side (p : EndDomain) (_ : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      F (ASDGeometry.endPoint G side p hp) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := originalFiberSmooth E
  classical
  intro side p ht hp
  let f := ASDGeometry.openEndMap (d := d) side
  let q := ASDGeometry.endPoint G side p hp
  let a := ASDGeometry.endBoundaryPoint G side p hp
  let e := if side then E.outer else E.inner
  let ep := e.pullback (FramedLine.complementInclusion G)
  have hMem : MemTrivializationAtlas e := by dsimp only [e]; split <;> infer_instance
  letI : MemTrivializationAtlas ep := ⟨⟨e, hMem, rfl⟩⟩
  have hLin : e.IsLinear ℂ := by dsimp only [e]; split <;> infer_instance
  letI := hLin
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

end PhysicalParallelEnd

section AffineRepresentative
open CovariantSobolev
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

private def actualFiberBracket (q : ASDGeometry.Complement G)
    (t u : ASDAdjoint.Fiber E q) : ASDAdjoint.Fiber E q := by
  let V := E.Fiber q
  let a := ASDAdjoint.AdjointFiber.toEnd V t
  let b := ASDAdjoint.AdjointFiber.toEnd V u
  have ha : a.adjoint = -a := skewAdjoint.mem_iff.mp t.property.1
  have hb : b.adjoint = -b := skewAdjoint.mem_iff.mp u.property.1
  refine ⟨(ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm (a * b - b * a), ?_⟩
  constructor
  · change (a * b - b * a).adjoint = -(a * b - b * a)
    simp only [map_sub, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ha, hb, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg]
    abel
  · change LinearMap.trace ℂ V (a.toLinearMap * b.toLinearMap - b.toLinearMap * a.toLinearMap) = 0
    rw [map_sub, LinearMap.trace_mul_comm, sub_self]

private theorem actualFiberBracket_action (q : ASDGeometry.Complement G)
    (t u : ASDAdjoint.Fiber E q) (w : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (actualFiberBracket E q t u) w =
      ASDAdjoint.AdjointFiber.toEnd _ t (ASDAdjoint.AdjointFiber.toEnd _ u w) -
      ASDAdjoint.AdjointFiber.toEnd _ u (ASDAdjoint.AdjointFiber.toEnd _ t w) := by
  let L := ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)
  let A := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) t
  let B := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) u
  have h := ContinuousLinearEquiv.apply_symm_apply L (A * B - B * A)
  exact congrArg (fun f : E.Fiber q →L[ℂ] E.Fiber q => f w) h

set_option linter.style.haveILetI false in
private theorem actual_affine_curvature_representation (g : ASDGeometry.Metric G)
    (A : ASDConfiguration.SmoothSU2Connection E)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (F₀ : ASDClosedGraph.TwoForm E)
    (a : ASDAdjoint.CovariantTensor E 1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    SmoothTensor ASDAdjoint.AdjointModel a →
    (∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ASDAdjoint.SmoothOriginalSection E s → ∀ q : ASDGeometry.Complement G,
      let tX := a q ![X q]
      let tY := a q ![Y q]
      let dt := jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![X q,Y q] -
        jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![Y q,X q]
      ASDClosedGraph.nativeCurvatureAction E (ASDAdjoint.addToConnection E A.val.val a) X Y s q =
        ASDAdjoint.AdjointFiber.toEnd _ (F₀ q ![X q,Y q]) (s q) +
          ASDAdjoint.AdjointFiber.toEnd _ dt (s q) +
          ASDAdjoint.AdjointFiber.toEnd _ tX (ASDAdjoint.AdjointFiber.toEnd _ tY (s q)) -
          ASDAdjoint.AdjointFiber.toEnd _ tY (ASDAdjoint.AdjointFiber.toEnd _ tX (s q))) →
    ∃ F : ASDClosedGraph.TwoForm E,
      ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E A.val.val a) F ∧
      ∀ (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) (w : E.Fiber q),
        let da := jetAt ASDAdjoint.AdjointModel g D.val a 1 q
        ASDAdjoint.AdjointFiber.toEnd _ (F q ![X,Y]) w =
          ASDAdjoint.AdjointFiber.toEnd _ (F₀ q ![X,Y]) w +
          ASDAdjoint.AdjointFiber.toEnd _ (da ![X,Y] - da ![Y,X]) w +
          ASDAdjoint.AdjointFiber.toEnd _ (a q ![X]) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![Y]) w) -
          ASDAdjoint.AdjointFiber.toEnd _ (a q ![Y]) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![X]) w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ha hAction
  let Δ := AdjointFirstCovariantTensor.firstTensor E J g D.val a ha
  let k (q : ASDGeometry.Complement G) := ASDGeometry.tangentCoordinates G q
  let U (q : ASDGeometry.Complement G) := actualFrame E q q
  let f (q : ASDGeometry.Complement G) := AdjointUnitaryConjugation.adjointConjugation E q (U q)
  let Q (q : ASDGeometry.Complement G) :=
    (f q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      ((Δ q).compContinuousLinearMap (fun _ => (k q).symm.toContinuousLinearMap))
  let b (q : ASDGeometry.Complement G) : Model 4 →L[ℝ] ASDAdjoint.AdjointModel :=
    (f q).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((a q).toContinuousLinearMap (fun _ => 0) 0).comp (k q).symm.toContinuousLinearMap)
  let c (q : ASDGeometry.Complement G) : Model 4 →L[ℝ] Model 4 →L[ℝ] ASDAdjoint.AdjointModel :=
    (continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Q q).curryLeft
  have htuple {W : Type*} (w : W) : (![w] : Fin 1 → W) = fun _ => w := by
    funext i
    fin_cases i
    rfl
  have hc (q : ASDGeometry.Complement G) (x y : Model 4) :
      c q x y = f q (Δ q ![(k q).symm x,(k q).symm y]) := by
    change Q q (Fin.cons x (fun _ => y)) = _
    simp only [Q, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 2
  have hb (q : ASDGeometry.Complement G) (x : Model 4) : b q x = f q (a q ![(k q).symm x]) := by
    change f q (a q (Function.update (fun _ => 0) 0 ((k q).symm x))) = _
    congr 2
    funext i
    fin_cases i
    simp
  let br := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
  let bracket (q : ASDGeometry.Complement G) :=
    (ContinuousLinearMap.precomp ASDAdjoint.AdjointModel (b q)).comp
      (br.comp (b q))
  let B (q : ASDGeometry.Complement G) := c q - (c q).flip + bracket q
  have hB (q : ASDGeometry.Complement G) (x : Model 4) : B q x x = 0 := by
    change (c q x x - c q x x) + br (b q x) (b q x) = 0
    rw [sub_self,zero_add]
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (br (b q x) (b q x)) = 0
    rw [KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear_full_value,sub_self]
  let T (q : ASDGeometry.Complement G) :=
    (f q).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
      ((alternating₂ (B q) (hB q)).compContinuousLinearMap (k q).toContinuousLinearMap)
  let Fa : ASDClosedGraph.TwoForm E := fun q => F₀ q + T q
  have hRepr (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) :
      T q ![X,Y] = (Δ q ![X,Y] - Δ q ![Y,X]) + actualFiberBracket E q (a q ![X]) (a q ![Y]) := by
    apply (f q).injective
    change f q ((f q).symm (alternating₂ (B q) (hB q) ![k q X,k q Y])) = _
    rw [(f q).apply_symm_apply,alternating₂_apply]
    change (c q (k q X) (k q Y) - c q (k q Y) (k q X)) + br (b q (k q X)) (b q (k q Y)) = _
    rw [hc,hc,hb,hb]
    simp only [ContinuousLinearEquiv.symm_apply_apply,map_add,map_sub]
    congr 1
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd SU2Model _ = ASDAdjoint.AdjointFiber.toEnd SU2Model _
    rw [KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear_full_value]
    have h := fun t => congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q (U q)) t
    rw [h,h,h]
    apply ContinuousLinearMap.ext
    intro s
    change (U q) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![X])
        ((U q).symm ((U q) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![Y]) ((U q).symm s))))) -
      (U q) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![Y])
        ((U q).symm ((U q) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![X]) ((U q).symm s))))) =
      (U q) (ASDAdjoint.AdjointFiber.toEnd _ (actualFiberBracket E q (a q ![X]) (a q ![Y])) ((U q).symm s))
    rw [actualFiberBracket_action,map_sub,(U q).symm_apply_apply,(U q).symm_apply_apply]
  have hFa (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) (w : E.Fiber q) :
      let da := jetAt ASDAdjoint.AdjointModel g D.val a 1 q
      ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![X,Y]) w =
        ASDAdjoint.AdjointFiber.toEnd _ (F₀ q ![X,Y]) w +
        ASDAdjoint.AdjointFiber.toEnd _ (da ![X,Y] - da ![Y,X]) w +
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![X]) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![Y]) w) -
        ASDAdjoint.AdjointFiber.toEnd _ (a q ![Y]) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![X]) w) := by
    have hD := AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val a ha q
    change ASDAdjoint.AdjointFiber.realEndInclusion _ (F₀ q ![X,Y] + T q ![X,Y]) w = _
    rw [hRepr,hD]
    simp only [map_add, add_apply]
    change _ + (_ + ASDAdjoint.AdjointFiber.toEnd _ (actualFiberBracket E q (a q ![X]) (a q ![Y])) w) = _
    rw [actualFiberBracket_action]
    have hSame (Z : ASDAdjoint.Fiber E q) :
        ASDAdjoint.AdjointFiber.realEndInclusion _ Z w = ASDAdjoint.AdjointFiber.toEnd _ Z w := rfl
    rw [hSame,hSame]
    abel
  refine ⟨Fa, ?_, hFa⟩
  intro X Y w hX hY hw q
  exact (hAction X Y w hX hY hw q).trans (hFa q (X q) (Y q) (w q)).symm

end AffineRepresentative

section AdjointCartan
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

set_option linter.style.haveILetI false in
private theorem original_adjoint_cartan_is_bracket
    (A : ASDConfiguration.SmoothSU2Connection E)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (X Y : ASDConfiguration.VectorField (G := G)) (T : ASDAdjoint.Section E),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ASDAdjoint.SmoothSection E J T → ∀ q : ASDGeometry.Complement G,
      D.val (fun p => D.val T p (Y p)) q (X q) -
        D.val (fun p => D.val T p (X p)) q (Y q) -
        D.val T q (_root_.VectorField.mlieBracket (𝓡 4) X Y q) =
      actualFiberBracket E q (F q ![X q,Y q]) (T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := originalFiberSmooth E
  intro X Y T hX hY hT q
  apply Subtype.ext
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_surjective_at E q w
  let A₀ := A.val.val
  let applyT (Q : ASDAdjoint.Section E) (t : ASDAdjoint.OriginalSection E)
      : ASDAdjoint.OriginalSection E := fun p => ASDAdjoint.AdjointFiber.toEnd _ (Q p) (t p)
  let SX (Z : ASDConfiguration.VectorField (G := G)) (t : ASDAdjoint.OriginalSection E) :
      ASDAdjoint.OriginalSection E := fun p => A₀ t p (Z p)
  let TX (Z : ASDConfiguration.VectorField (G := G)) : ASDAdjoint.Section E :=
    fun p => D.val T p (Z p)
  have hSX (Z : ASDConfiguration.VectorField (G := G)) (t : ASDAdjoint.OriginalSection E)
      (hZ : ASDConfiguration.SmoothVectorField Z) (ht : ASDAdjoint.SmoothOriginalSection E t) :
      ASDAdjoint.SmoothOriginalSection E (SX Z t) := by
    have h := A.val.property.contMDiff.contMDiff (σ := t) (by simpa using ht.contMDiffOn)
    intro p
    exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hZ p)
  have hTX (Z : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      ASDAdjoint.SmoothSection E J (TX Z) := by
    have h := D.property.1.contMDiff.contMDiff (σ := T) (by simpa using hT.contMDiffOn)
    intro p
    exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hZ p)
  have hApp (Q : ASDAdjoint.Section E) (t : ASDAdjoint.OriginalSection E)
      (hQ : ASDAdjoint.SmoothSection E J Q) (ht : ASDAdjoint.SmoothOriginalSection E t) :
      ASDAdjoint.SmoothOriginalSection E (applyT Q t) := by
    have h := J.inclusion_smooth.comp hQ
    intro p
    exact (h p).clm_bundle_apply (ht p)
  have hP (Q : ASDAdjoint.Section E) (t : ASDAdjoint.OriginalSection E)
      (hQ : ASDAdjoint.SmoothSection E J Q) (ht : ASDAdjoint.SmoothOriginalSection E t)
      (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p) :
      ASDAdjoint.AdjointFiber.toEnd _ (D.val Q p v) (t p) =
        A₀ (applyT Q t) p v -
          ASDAdjoint.AdjointFiber.toEnd _ (Q p) (A₀ t p v) :=
    D.property.2 Q t hQ ht p v
  have hS (Z : ASDConfiguration.VectorField (G := G)) :
      applyT (TX Z) s = SX Z (applyT T s) - applyT T (SX Z s) := by
    funext p
    exact hP T s hT hs p (Z p)
  have hIter (Z W : ASDConfiguration.VectorField (G := G))
      (hZ : ASDConfiguration.SmoothVectorField Z) (_hW : ASDConfiguration.SmoothVectorField W) :
      ASDAdjoint.AdjointFiber.toEnd _ (D.val (TX Z) q (W q)) (s q) =
        A₀ (SX Z (applyT T s)) q (W q) -
        ASDAdjoint.AdjointFiber.toEnd _ (D.val T q (W q)) (A₀ s q (Z q)) -
        ASDAdjoint.AdjointFiber.toEnd _ (T q) (A₀ (SX Z s) q (W q)) -
        ASDAdjoint.AdjointFiber.toEnd _ (D.val T q (Z q)) (A₀ s q (W q)) := by
    have he := hP (TX Z) s (hTX Z hZ) hs q (W q)
    rw [hS Z] at he
    let s₁ := SX Z (applyT T s)
    let s₂ := applyT T (SX Z s)
    have h₁ := hSX Z (applyT T s) hZ (hApp T s hT hs)
    have h₂ := hApp T (SX Z s) hT (hSX Z s hZ hs)
    have hsAdd : s₁ - s₂ + s₂ = s₁ := sub_add_cancel _ _
    have hh := A₀.isCovariantDerivativeOnUniv.add
      (((h₁ q).sub_section (h₂ q)).mdifferentiableAt (by simp))
      ((h₂ q).mdifferentiableAt (by simp)) (mem_univ q)
    change A₀ (s₁-s₂+s₂) q = A₀ (s₁-s₂) q + A₀ s₂ q at hh
    rw [hsAdd] at hh
    have hAdd : A₀ (s₁-s₂) q = A₀ s₁ q - A₀ s₂ q := by
      rw [eq_sub_iff_add_eq]
      exact hh.symm
    change _ = A₀ (s₁-s₂) q (W q) - _ at he
    rw [hAdd] at he
    simp only [sub_apply] at he
    change _ = A₀ (SX Z (applyT T s)) q (W q) - A₀ (applyT T (SX Z s)) q (W q) - _ at he
    have hCross := hP T (SX Z s) hT (hSX Z s hZ hs) q (W q)
    change ASDAdjoint.AdjointFiber.toEnd _ (D.val T q (W q)) (A₀ s q (Z q)) =
      A₀ (applyT T (SX Z s)) q (W q) -
      ASDAdjoint.AdjointFiber.toEnd _ (T q) (A₀ (SX Z s) q (W q)) at hCross
    rw [eq_add_of_sub_eq hCross.symm] at he
    rw [he]
    abel
  let L := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
  rw [← hsq]
  change (L (D.val (TX Y) q (X q) - D.val (TX X) q (Y q) -
    D.val T q (_root_.VectorField.mlieBracket (𝓡 4) X Y q))) (s q) =
      ASDAdjoint.AdjointFiber.toEnd _ (actualFiberBracket E q (F q ![X q,Y q]) (T q)) (s q)
  simp only [map_sub, sub_apply]
  change _ - _ - ASDAdjoint.AdjointFiber.toEnd _ (D.val T q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) (s q) = _
  rw [show L (D.val (TX Y) q (X q)) (s q) = _ from hIter Y X hY hX,
    show L (D.val (TX X) q (Y q)) (s q) = _ from hIter X Y hX hY,
    hP T s hT hs, actualFiberBracket_action,
    ← hF X Y (applyT T s) hX hY (hApp T s hT hs) q, ← hF X Y s hX hY hs q]
  unfold ASDClosedGraph.nativeCurvatureAction
  change _ = (A₀ (SX Y (applyT T s)) q (X q) - A₀ (SX X (applyT T s)) q (Y q) -
    A₀ (applyT T s) q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) -
    (ASDAdjoint.AdjointFiber.toEnd _ (T q))
      (A₀ (SX Y s) q (X q) - A₀ (SX X s) q (Y q) -
        A₀ s q (_root_.VectorField.mlieBracket (𝓡 4) X Y q))
  simp only [map_sub]
  abel

end AdjointCartan

section CartanRecovery
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Matrix Matrix.Norms.Elementwise

private abbrev AdModel := ASDAdjoint.AdjointModel

private def matrixCoordinates :
    (SU2Model →ₗ[ℂ] SU2Model) ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin 2) ℂ)

private def modelToSU2 (a : AdModel) : su2 := by
  let A := ASDAdjoint.AdjointFiber.toEnd SU2Model a
  have hA : A.adjoint = -A := skewAdjoint.mem_iff.mp a.property.1
  refine ⟨matrixCoordinates A.toLinearMap, ?_⟩
  rw [mem_su2]
  constructor
  · change star (matrixCoordinates A.toLinearMap) = _
    rw [← map_star]
    change matrixCoordinates A.toLinearMap.adjoint = _
    have hL : LinearMap.adjoint A.toLinearMap = -A.toLinearMap :=
      (ContinuousLinearMap.adjoint_toLinearMap A).symm.trans (congrArg ContinuousLinearMap.toLinearMap hA)
    rw [hL]
    exact map_neg matrixCoordinates A.toLinearMap
  · change Matrix.trace (LinearMap.toMatrix _ _ A.toLinearMap) = 0
    rw [← LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis]
    exact a.property.2

private theorem modelToSU2_injective : Function.Injective modelToSU2 := by
  intro a b h
  apply Subtype.ext
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
  apply ContinuousLinearMap.coe_injective
  apply matrixCoordinates.injective
  exact congrArg Subtype.val h

private theorem modelToSU2_surjective : Function.Surjective modelToSU2 := by
  intro a
  let A : SU2Model →L[ℂ] SU2Model := (matrixCoordinates.symm a.val).toContinuousLinearMap
  have hA : A.adjoint = -A := by
    apply ContinuousLinearMap.coe_injective
    apply matrixCoordinates.injective
    rw [show A.adjoint.toLinearMap = LinearMap.adjoint A.toLinearMap from ContinuousLinearMap.adjoint_toLinearMap A]
    change matrixCoordinates (star (matrixCoordinates.symm a.val)) = matrixCoordinates (-matrixCoordinates.symm a.val)
    rw [map_star, map_neg, matrixCoordinates.apply_symm_apply]
    exact a.property.1
  have ht : LinearMap.trace ℂ SU2Model A.toLinearMap = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis]
    change Matrix.trace (matrixCoordinates (matrixCoordinates.symm a.val)) = 0
    rw [matrixCoordinates.apply_symm_apply]
    exact a.property.2
  let b : AdModel := ⟨(ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm A,
    ⟨by
      apply skewAdjoint.mem_iff.mpr
      change ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model)
        ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm A)).adjoint =
        -(ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model)
          ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm A)
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hA,
      by
        change LinearMap.trace ℂ SU2Model
          ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model)
            ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm A)).toLinearMap = 0
        rwa [ContinuousLinearEquiv.apply_symm_apply]⟩⟩
  refine ⟨b, ?_⟩
  apply Subtype.ext
  change matrixCoordinates ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model)
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm A)).toLinearMap = a.val
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact matrixCoordinates.apply_symm_apply _

private theorem model_bracket_determines_coefficient
    (br : AdModel →L[ℝ] AdModel →L[ℝ] AdModel)
    (hbr : ∀ t u, ASDAdjoint.AdjointFiber.toEnd SU2Model (br t u) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model t * ASDAdjoint.AdjointFiber.toEnd SU2Model u -
      ASDAdjoint.AdjointFiber.toEnd SU2Model u * ASDAdjoint.AdjointFiber.toEnd SU2Model t) :
    Function.Injective br := by
  have hMap (a b : AdModel) : modelToSU2 (br a b) = ⁅modelToSU2 a, modelToSU2 b⁆ := by
    apply Subtype.ext
    change matrixCoordinates (ASDAdjoint.AdjointFiber.toEnd SU2Model (br a b)).toLinearMap =
      matrixCoordinates (ASDAdjoint.AdjointFiber.toEnd SU2Model a).toLinearMap *
          matrixCoordinates (ASDAdjoint.AdjointFiber.toEnd SU2Model b).toLinearMap -
        matrixCoordinates (ASDAdjoint.AdjointFiber.toEnd SU2Model b).toLinearMap *
          matrixCoordinates (ASDAdjoint.AdjointFiber.toEnd SU2Model a).toLinearMap
    rw [hbr]
    change matrixCoordinates ((ASDAdjoint.AdjointFiber.toEnd SU2Model a).toLinearMap *
        (ASDAdjoint.AdjointFiber.toEnd SU2Model b).toLinearMap -
        (ASDAdjoint.AdjointFiber.toEnd SU2Model b).toLinearMap *
        (ASDAdjoint.AdjointFiber.toEnd SU2Model a).toLinearMap) = _
    rw [map_sub, map_mul, map_mul]
  intro a b h
  apply modelToSU2_injective
  apply su2_lie_left_injective
  intro c
  obtain ⟨d,rfl⟩ := modelToSU2_surjective c
  rw [← hMap, ← hMap, h]

private theorem model_bracket_has_continuous_left_inverse
    (br : AdModel →L[ℝ] AdModel →L[ℝ] AdModel)
    (hbr : Function.Injective br) :
    ∃ L : (AdModel →L[ℝ] AdModel) →L[ℝ] AdModel, Function.LeftInverse L br := by
  let L := br.toLinearMap.leftInverse.toContinuousLinearMap
  exact ⟨L, fun a => LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hbr) a⟩

end CartanRecovery

section CurvatureOnActualCover
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open private cover_local_lift_smooth cover_bracket
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ}

set_option linter.style.haveILetI false in
private theorem cover_curvature_action_is_adjoint_curvature
    (g : ASDGeometry.Metric G) (gc : SmoothMetric (n := 4) (Model 4))
    (A : ASDConfiguration.SmoothSU2Connection E) (D : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F)
    (C : ASDAdjoint.OrbifoldChart E ν omega)
    (B : Model 4 → Model 4 →L[ℝ] AdModel →L[ℝ] AdModel)
    (hB : ASDAdjoint.CoverConnectionCondition E C J A.val.val D B) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v w : Model 4),
      gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
      g.tensor (ASDAdjoint.coverPoint ν C.chart z) (ASDAdjoint.coverTangent ν C.chart z v)
        (ASDAdjoint.coverTangent ν C.chart z w)) →
    ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v w : Model 4),
      coordinateCurvature B z.val v w =
      originalModelCommutatorBilinear
        (C.fiberIsometry z (F (ASDAdjoint.coverPoint ν C.chart z)
          ![ASDAdjoint.coverTangent ν C.chart z v, ASDAdjoint.coverTangent ν C.chart z w])) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hMetric z v w
  let I := 𝓘(ℝ,Model 4)
  let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let pc := ASDAdjoint.coverPoint ν C.chart
  let tangent := ASDAdjoint.coverTangent ν C.chart
  let q := pc z
  have hGeom := original_complement_cover_local_metric_data G (Nat.ne_of_gt C.positive_order)
    C.chart g gc (fun z v w => (hMetric z v w).symm)
  obtain ⟨e,L,hL,hz,hLO,hse,heval,he,hei,_⟩ := hGeom z
  have heval' (y : Model 4) (hy : y ∈ L) : e y = pc ⟨y,hLO hy⟩ := heval ⟨y,hLO hy⟩ hy
  have heq : e z.val = q := heval z hz
  have htan (y : Model 4) (hy : y ∈ L) :
      ∀ r : Model 4, tangent ⟨y,hLO hy⟩ r =
        mfderiv I (𝓡 4) e y r := by
    have hCover : (Subtype.val ∘ e : Model 4 → Completion.Ambient d) =ᶠ[𝓝 y]
      ASDGeometry.uniformizingMap G ν C.chart := by
      filter_upwards [hL.mem_nhds hy] with t ht
      exact congrArg Subtype.val (heval' t ht)
    intro r
    exact (original_complement_cover_mfderiv_eq_native_coverTangent G ν C.chart ⟨y,hLO hy⟩
      e (he y hy) hCover r).symm
  obtain ⟨X,hX,hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (tangent z v)
  obtain ⟨Y,hY,hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (tangent z w)
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨T,hT,hTq⟩ := smooth_test_through (F := AdModel)
    (E := ASDAdjoint.Fiber E) q ((C.fiberIsometry z).symm t)
  let read := ASDAdjoint.localLift E C
  let dX : ASDAdjoint.Section E := fun y => D.val T y (X y)
  let dY : ASDAdjoint.Section E := fun y => D.val T y (Y y)
  let pull := _root_.VectorField.mpullback I (𝓡 4) e
  let mbr := _root_.VectorField.mlieBracket (𝓡 4) X Y
  have hDx (Z : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      ASDAdjoint.SmoothSection E J (fun y => D.val T y (Z y)) := by
    have h := D.property.1.contMDiff.contMDiff (σ := T) (by simpa using hT.contMDiffOn)
    intro p
    exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hZ p)
  have hTangent (y : Model 4) (hy : y ∈ L) (Z : ASDConfiguration.VectorField (G := G)) :
      tangent ⟨y,hLO hy⟩ (pull Z y) = Z (pc ⟨y,hLO hy⟩) := by
    rw [htan y hy]
    change mfderiv I (𝓡 4) e y ((mfderiv I (𝓡 4) e y).inverse (Z (e y))) = _
    rw [← heval' y hy]
    exact ((hei y hy).inverse_apply_eq.mp rfl).symm
  have hRead (y : Model 4) (hy : y ∈ L) (S : ASDAdjoint.Section E)
      (hS : ASDAdjoint.SmoothSection E J S) (Z : ASDConfiguration.VectorField (G := G)) :
      coordinateConnection B (pull Z) (read S) y =
        C.fiberIsometry ⟨y,hLO hy⟩ (D.val S (pc ⟨y,hLO hy⟩) (Z (pc ⟨y,hLO hy⟩))) := by
    have h := hB.2.2 S hS ⟨y,hLO hy⟩ (pull Z y)
    rw [fderivWithin_of_mem_nhds (C.offAxis_open.mem_nhds (hLO hy)),hTangent y hy Z] at h
    exact h
  have hReadAt (S : ASDAdjoint.Section E) (hS : ASDAdjoint.SmoothSection E J S)
      (Z : ASDConfiguration.VectorField (G := G)) :
      coordinateConnection B (pull Z) (read S) z.val =
        C.fiberIsometry z (D.val S q (Z q)) := hRead z.val hz S hS Z
  have hRX : read dX =ᶠ[𝓝 z.val] coordinateConnection B (pull X) (read T) := by
    filter_upwards [hL.mem_nhds hz] with y hy
    rw [hRead y hy T hT X]
    unfold read ASDAdjoint.localLift
    rw [dite_eq_left (hLO hy)]
  have hRY : read dY =ᶠ[𝓝 z.val] coordinateConnection B (pull Y) (read T) := by
    filter_upwards [hL.mem_nhds hz] with y hy
    rw [hRead y hy T hT Y]
    unfold read ASDAdjoint.localLift
    rw [dite_eq_left (hLO hy)]
  have hPullX : pull X z.val = v := by
    change (mfderiv I (𝓡 4) e z.val).inverse (X (e z.val)) = v
    rw [heq,hXq]
    exact (hei _ hz).inverse_apply_eq.mpr (htan _ hz _)
  have hPullY : pull Y z.val = w := by
    change (mfderiv I (𝓡 4) e z.val).inverse (Y (e z.val)) = w
    rw [heq,hYq]
    exact (hei _ hz).inverse_apply_eq.mpr (htan _ hz _)
  have hReadT : read T z.val = t := by
    unfold read ASDAdjoint.localLift
    rw [dite_eq_left z.property]
    exact (congrArg (C.fiberIsometry z) hTq).trans ((C.fiberIsometry z).apply_symm_apply t)
  have hZ : pull mbr z.val = _root_.VectorField.lieBracket ℝ (pull X) (pull Y) z.val := by
    letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) (ASDGeometry.Complement G) := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    have hb := _root_.VectorField.mpullback_mlieBracket (I := I) (I' := 𝓡 4)
      ((hX (e z.val)).mdifferentiableAt (by simp)) ((hY (e z.val)).mdifferentiableAt (by simp))
      (he _ hz) (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    convert hb using 1
    change _ = _root_.VectorField.mlieBracketWithin I (pull X) (pull Y) univ z.val
    rw [_root_.VectorField.mlieBracketWithin_eq_lieBracketWithin, _root_.VectorField.lieBracketWithin_univ]
  have hDiff (Z : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      DifferentiableAt ℝ (pull Z) z.val := by
    have hp := (hZ (e z.val)).mpullback_vectorField_preimage (he _ hz) (hei _ hz) (m := ∞) (by simp)
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt).mp hp).differentiableAt (by simp)
  have hSlope := ((hB.1 z.val z.property.1).contDiffAt
    (C.uniformizing_open.mem_nhds z.property.1)).differentiableAt (by simp)
  have hTread := ((cover_local_lift_smooth E J C T hT _ z.property).contDiffAt
    (C.offAxis_open.mem_nhds z.property))
  have hCartan := coordinate_cartan_of_germs B (pull X) (pull Y) (pull mbr)
    (read T) (read dX) (read dY) z.val hSlope (hDiff X hX) (hDiff Y hY) hTread hRX hRY hZ
  rw [hReadAt dY (hDx Y hY) X,hReadAt dX (hDx X hX) Y,hReadAt T hT mbr,
    hPullX,hPullY,hReadT] at hCartan
  have hA := original_adjoint_cartan_is_bracket E J A D F hF X Y T hX hY hT q
  have hLHS := congrArg (C.fiberIsometry z) hA
  rw [map_sub,map_sub,hCartan] at hLHS
  have hBr : actualFiberBracket E q (F q ![X q,Y q]) (T q) =
      originalAdjointCommutator (E.Fiber q) (F q ![X q,Y q]) (T q) := by
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ _ = ASDAdjoint.AdjointFiber.toEnd _ _
    apply ContinuousLinearMap.ext
    intro s
    rw [actualFiberBracket_action]
    rfl
  rw [hBr,cover_bracket,hTq,(C.fiberIsometry z).apply_symm_apply,hXq,hYq] at hLHS
  exact hLHS

end CurvatureOnActualCover

section SmoothRecoveredCover
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private def recoveredCoverOperator
    (L : (AdModel →L[ℝ] AdModel) →L[ℝ] AdModel) :
    (Model 4 →L[ℝ] Model 4 →L[ℝ] AdModel →L[ℝ] AdModel) →L[ℝ]
      (Model 4 [×2]→L[ℝ] AdModel) :=
  let curry := (continuousMultilinearCurryFin1 ℝ (Model 4) AdModel).symm.toContinuousLinearEquiv
  let d₀ := (ContinuousLinearMap.compL ℝ (Model 4) (AdModel →L[ℝ] AdModel) AdModel) L
  let d₁ := (ContinuousLinearMap.compL ℝ (Model 4)
    (Model 4 →L[ℝ] AdModel →L[ℝ] AdModel) (Model 4 →L[ℝ] AdModel)) d₀
  let d₂ := (ContinuousLinearMap.compL ℝ (Model 4) (Model 4 →L[ℝ] AdModel)
    (Model 4 [×1]→L[ℝ] AdModel)) curry.toContinuousLinearMap
  let d₃ := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin 2 => Model 4) AdModel).symm.toContinuousLinearEquiv.toContinuousLinearMap
  d₃.comp (d₂.comp d₁)

private def recoveredCoverCurvature
    (L : (AdModel →L[ℝ] AdModel) →L[ℝ] AdModel)
    (B : Model 4 → Model 4 →L[ℝ] AdModel →L[ℝ] AdModel) (x : Model 4) :
    (Model 4 [×2]→L[ℝ] AdModel) :=
  recoveredCoverOperator L (bilinearCurvature B x)

private theorem recoveredCoverCurvature_value
    (L : (AdModel →L[ℝ] AdModel) →L[ℝ] AdModel)
    (B : Model 4 → Model 4 →L[ℝ] AdModel →L[ℝ] AdModel) (x : Model 4)
    (v : Fin 2 → Model 4) :
    recoveredCoverCurvature L B x v = L (coordinateCurvature B x (v 0) (v 1)) := by
  change L (bilinearCurvature B x (v 0) (v 1)) = _
  rw [bilinearCurvature_apply]

private theorem recoveredCoverCurvature_smooth
    (L : (AdModel →L[ℝ] AdModel) →L[ℝ] AdModel)
    (B : Model 4 → Model 4 →L[ℝ] AdModel →L[ℝ] AdModel)
    (U : Set (Model 4)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (recoveredCoverCurvature L B) U := by
  have hB' : ContDiffOn ℝ ∞ (fderiv ℝ B) U :=
    hB.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) hU (by simp)
  have hEval (v w : Model 4) : ContDiffOn ℝ ∞
      (fun x => coordinateCurvature B x v w) U := by
    have hL : ContDiffOn ℝ ∞ (fun x => fderiv ℝ B x v w) U :=
      (hB'.clm_apply (contDiffOn_const (c := v))).clm_apply (contDiffOn_const (c := w))
    have hR : ContDiffOn ℝ ∞ (fun x => fderiv ℝ B x w v) U :=
      (hB'.clm_apply (contDiffOn_const (c := w))).clm_apply (contDiffOn_const (c := v))
    have hv : ContDiffOn ℝ ∞ (fun x => B x v) U := hB.clm_apply (contDiffOn_const (c := v))
    have hw : ContDiffOn ℝ ∞ (fun x => B x w) U := hB.clm_apply (contDiffOn_const (c := w))
    simpa only [coordinateCurvature] using
      (((hL.sub hR).add (hv.clm_comp hw)).sub (hw.clm_comp hv))
  have hbil : ContDiffOn ℝ ∞ (fun x => bilinearCurvature B x) U :=
    (contDiffOn_clm_apply (f := fun x => bilinearCurvature B x)).mpr fun v =>
      (contDiffOn_clm_apply (f := fun x => bilinearCurvature B x v)).mpr fun w => by
        simpa only [bilinearCurvature_apply] using hEval v w
  let P := Model 4 →L[ℝ] Model 4 →L[ℝ] AdModel →L[ℝ] AdModel
  let Q := (Model 4 [×2]→L[ℝ] AdModel)
  let op : P →L[ℝ] Q := recoveredCoverOperator L
  have hOp : ContDiff ℝ ∞ (op : P → Q) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := P) (F := Q) (n := (∞ : ℕ∞ω)) op
  exact hOp.comp_contDiffOn hbil

set_option linter.style.haveILetI false in
private theorem original_curvature_has_smooth_cover_lift
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (gc : SmoothMetric (n := 4) (Model 4))
    (A : ASDConfiguration.SmoothSU2Connection E) (D : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F)
    (C : ASDAdjoint.OrbifoldChart E ν omega)
    (B : Model 4 → Model 4 →L[ℝ] AdModel →L[ℝ] AdModel)
    (hB : ASDAdjoint.CoverConnectionCondition E C J A.val.val D B) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v w : Model 4),
      gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
      g.tensor (ASDAdjoint.coverPoint ν C.chart z) (ASDAdjoint.coverTangent ν C.chart z v)
        (ASDAdjoint.coverTangent ν C.chart z w)) →
    ∃ f : Model 4 → (Model 4 [×2]→L[ℝ] AdModel),
      ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
      (∀ x v, f x ![v,v] = 0) ∧
      ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 2 → Model 4),
        f z.val v = C.fiberIsometry z
          (F (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hMetric
  have hInject := model_bracket_determines_coefficient originalModelCommutatorBilinear
    originalModelCommutatorBilinear_full_value
  obtain ⟨L,hL⟩ := model_bracket_has_continuous_left_inverse originalModelCommutatorBilinear hInject
  refine ⟨recoveredCoverCurvature L B,
    recoveredCoverCurvature_smooth L B _ C.uniformizing_open hB.1,?_,?_⟩
  · intro x v
    rw [recoveredCoverCurvature_value]
    simp [coordinateCurvature]
  · intro z v
    rw [recoveredCoverCurvature_value,
      cover_curvature_action_is_adjoint_curvature E J g gc A D F hF C B hB hMetric]
    rw [hL]
    congr 2
    funext i
    fin_cases i <;> rfl

end SmoothRecoveredCover

section NativeReferenceSmooth
open CovariantSobolev

open private frameSet frameSet_open frameSet_self adjointCoordinates transitionInverse_smoothAt
  transitionInverse_apply transitionToFrame
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameCoefficient referenceFrameRealCoefficient reference_frame_coefficients_smooth
  frameReferenceTwoForm frameReferenceTwoForm_represents_at modelFrameTwoForm modelFrameTwoForm_apply
  modelAdjointRecover
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

set_option linter.style.haveILetI false in
private theorem actual_curvature_reads_same_reference_chart
    (A : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F)
    (b : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ U : Set (Model 4), IsOpen U → ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ φ U →
      MapsTo φ U (frameSet E b) →
      (∀ x ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) φ x).IsInvertible) →
      ∀ x ∈ U, F (φ x) = frameReferenceTwoForm E A b φ x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU hφ hInto hInv x hx
  let q := φ x
  apply ContinuousAlternatingMap.ext
  intro v
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  obtain ⟨X,hX,hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 0)
  obtain ⟨Y,hY,hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 1)
  obtain ⟨σ,hσ,hσq⟩ := smoothOriginalSection_surjective_at E q s
  have h := (hF X Y σ hX hY hσ q).symm.trans
    (frameReferenceTwoForm_represents_at E A b φ U hU hφ hInto hInv x hx X Y σ hX hY hσ)
  have hv : ![v 0,v 1] = v := by
    funext i
    fin_cases i <;> rfl
  change X (φ x) = v 0 at hXq
  change Y (φ x) = v 1 at hYq
  change σ (φ x) = s at hσq
  simpa only [q,hXq,hYq,hσq,hv,ASDAdjoint.AdjointFiber.toEnd,ASDAdjoint.FrobeniusEnd.toEnd] using h

set_option linter.style.haveILetI false in
private theorem actual_reference_curvature_is_smooth
    (A : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    SmoothTensor ASDAdjoint.AdjointModel (fun q => (F q).toContinuousMultilinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := originalFiberSmooth E
  intro a β z hz
  let P := ASDGeometry.Complement G
  let I := 𝓘(ℝ,Model 4)
  let c := extChartAt (𝓡 4) a
  let φ := c.symm
  let t := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let b := φ z
  let U := c.target ∩ φ ⁻¹' (frameSet E b ∩ t.baseSet)
  have hc : ContMDiffOn I (𝓡 4) ∞ φ c.target := contMDiffOn_extChartAt_symm a
  have hU : IsOpen U := hc.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target a)
    ((frameSet_open E b).inter t.open_baseSet)
  have hzU : z ∈ U := ⟨hz.1,frameSet_self E b,hz.2⟩
  have hi (x : Model 4) (hx : x ∈ U) : (mfderiv I (𝓡 4) φ x).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hx.1
    simpa only [ModelWithCorners.range_eq_univ,mfderivWithin_univ] using h
  have hEq := actual_curvature_reads_same_reference_chart E A F hF b φ U hU
    (hc.mono inter_subset_left) (fun x hx => hx.2.1) hi
  let v : Fin 2 → Model 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (β j)
  let B := referenceFrameRealCoefficient E A b φ
  let L := modelAdjointRecover
  let C (x : Model 4) := L (coordinateCurvature B x (v 0) (v 1))
  have hBc := reference_frame_coefficients_smooth E A b φ U hU
    (hc.mono inter_subset_left) (fun x hx => hx.2.1)
  have hB : ContDiffOn ℝ ∞ B U := by
    apply contDiffOn_clm_apply.mpr
    intro y
    exact (ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ).contDiff.comp_contDiffOn
      (hBc.clm_apply (contDiffOn_const (c := y)))
  have hB' := hB.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) hU (by simp)
  have hC : ContDiffOn ℝ ∞ C U := by
    apply L.contDiff.comp_contDiffOn
    unfold coordinateCurvature
    have h0 := hB.clm_apply (contDiffOn_const (c := v 0))
    have h1 := hB.clm_apply (contDiffOn_const (c := v 1))
    have d0 := (hB'.clm_apply (contDiffOn_const (c := v 0))).clm_apply (contDiffOn_const (c := v 1))
    have d1 := (hB'.clm_apply (contDiffOn_const (c := v 1))).clm_apply (contDiffOn_const (c := v 0))
    exact ((d0.sub d1).add (h0.clm_comp h1)).sub (h1.clm_comp h0)
  have hTr := transitionInverse_smoothAt E J b a b (frameSet_self E b) hz.2
  have hTrAt := (contMDiffAt_iff_contDiffAt).mp
    (hTr.comp z ((hc z hz.1).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hz.1)))
  apply ContDiffAt.contDiffWithinAt
  apply (hTrAt.clm_apply ((hC z hzU).contDiffAt (hU.mem_nhds hzU))).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hzU] with x hx
  rw [hEq x hx]
  have hRead :
      frameReferenceTwoForm E A b φ x (fun i => chartFrame a x (β i)) =
        (adjointCoordinates E b (φ x)).symm (C x) := by
    unfold frameReferenceTwoForm
    rw [ContinuousLinearMap.compContinuousAlternatingMap_coe,Function.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have he (i : Fin 2) : (mfderiv I (𝓡 4) φ x).inverse (chartFrame a x (β i)) = v i := by
      apply (hi x hx).inverse_apply_eq.mpr
      rfl
    let Lx := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap.comp
      (mfderiv I (𝓡 4) φ x).inverse
    have hv : (fun i : Fin 2 => Lx (chartFrame a x (β i))) = ![v 0,v 1] := by
      funext i
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
        ((mfderiv I (𝓡 4) φ x).inverse (chartFrame a x (β i))) = _
      rw [he i]
      fin_cases i <;> rfl
    change (adjointCoordinates E b (φ x)).symm
      (modelFrameTwoForm B x (fun i : Fin 2 => Lx (chartFrame a x (β i)))) = _
    rw [hv]
    rw [modelFrameTwoForm_apply]
  change (t ⟨φ x,frameReferenceTwoForm E A b φ x (fun i => chartFrame a x (β i))⟩).2 = _
  rw [hRead, ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ t hx.2.2]
  exact (transitionInverse_apply E J b a (φ x) hx.2.2 (C x)).symm

end NativeReferenceSmooth

section FiniteSupportMeasure

set_option linter.style.haveILetI false in
/-- Assemble a physical L² slot from the actual finite covering of its ambient support. -/
private theorem memLp_of_compact_ambient_support
    {M N V : Type*} [MeasurableSpace M] [TopologicalSpace M] [BorelSpace M]
    [TopologicalSpace N] [NormedAddCommGroup V] (i : M → N) (hi : Continuous i)
    (μ : Measure M) (f : M → V) (hf : AEStronglyMeasurable f μ)
    (K : Set N) (hK : IsCompact K) (hzero : ∀ q, i q ∉ K → f q = 0)
    (U : ℕ → Set N) (hUo : ∀ n, IsOpen (U n)) (hU : K ⊆ ⋃ n, U n)
    (hμ : ∀ n, μ (i ⁻¹' U n) < (∞ : ℝ≥0∞))
    (hbound : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ q, i q ∈ U n → ‖f q‖ ≤ C) :
    MemLp f 2 μ := by
  classical
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hUo hU
  let W := ⋃ n ∈ s, i ⁻¹' U n
  have hW : MeasurableSet W := MeasurableSet.biUnion s.countable_toSet
    (fun n _ => ((hUo n).preimage hi).measurableSet)
  have hWV : μ W < (∞ : ℝ≥0∞) := by
    exact lt_of_le_of_lt (measure_biUnion_finset_le s _) (ENNReal.sum_lt_top.mpr fun n _ => hμ n)
  have hWF {q : M} (hq : q ∉ W) : f q = 0 := by
    apply hzero
    intro h
    obtain ⟨n,hn,hnq⟩ := mem_iUnion₂.mp (hs h)
    exact hq (mem_iUnion₂.mpr ⟨n,hn,hnq⟩)
  have hInd : W.indicator f = f := by
    funext q
    by_cases hq : q ∈ W
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq _, hWF hq]
  choose C hC hb using hbound
  letI : IsFiniteMeasure (μ.restrict W) := ⟨by simpa [Measure.restrict_apply_univ] using hWV⟩
  rw [← hInd,memLp_indicator_iff_restrict hW]
  apply MemLp.of_bound hf.restrict (∑ n ∈ s, C n)
  filter_upwards [ae_restrict_mem hW] with q hq
  obtain ⟨n,hn,hqn⟩ := mem_iUnion₂.mp hq
  exact (hb n q hqn).trans (Finset.single_le_sum (fun j _ => hC j) hn)

end FiniteSupportMeasure

section JetsOnCompactCoverShells
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private def directionalJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (word : List (Fin 4)) (f : Model 4 → V) : Model 4 → V :=
  word.foldr (fun i f x => fderiv ℝ f x (EuclideanSpace.single i 1)) f

private theorem directionalJet_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (Model 4)} (hU : IsOpen U) (word : List (Fin 4))
    (f : Model 4 → V) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (directionalJet word f) U := by
  induction word with
  | nil => exact hf
  | cons i s ih =>
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ (directionalJet s f)) U :=
      ih.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) hU (by simp)
    exact hD.clm_apply (contDiffOn_const (c := EuclideanSpace.single i 1))

set_option linter.style.haveILetI false in
private theorem same_native_jet_is_bounded_on_actual_cover_shell
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hGeom : S.GeometryConditions) (s : Completion.Surface disk)
    (p m : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
    (θ : Model 4 → (Model 4 [×p]→L[ℝ] ASDAdjoint.AdjointModel))
    (Q : Set (Model 4)) (hQ : IsCompact Q) :
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ContDiffOn ℝ ∞ θ U →
    (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin p → Model 4), θ z.val v =
      C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    Q ⊆ U →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : ASDAdjoint.OffAxisSource ν C.chart), z.val ∈ Q →
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T m (ASDAdjoint.coverPoint ν C.chart z)‖ ≤ D := by
  let G := S.completion
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  dsimp only
  intro hT hθ read hQU
  obtain ⟨B,gc,coord,hB,hMetric,hcoord,hJets⟩ :=
    OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators.the_original_full_cover_covariant_jets_are_the_literal_finite_ordered_coordinate_combinations
      S hGeom s
  obtain ⟨coeff,hcoeff,hCoord,hShell⟩ := hJets p m
  obtain ⟨D,hD,_,hBound⟩ := hShell Q hQ hQU
  let f (i : Fin (m+1)) (w : Fin i.val → Fin 4) (z : Model 4) :=
    ‖directionalJet (List.ofFn w) ((coord p) ∘ θ) z‖
  have hCoord : ContDiffOn ℝ ∞ ((coord p) ∘ θ) U := (coord p).contDiff.comp_contDiffOn hθ
  have hSmooth (i : Fin (m+1)) (w : Fin i.val → Fin 4) : ContinuousOn (f i w) Q :=
    (directionalJet_contDiffOn C.uniformizing_open (List.ofFn w) _ hCoord).continuousOn.norm.mono hQU
  let b (z : Model 4) := ∑ i : Fin (m+1), ∑ w : Fin i.val → Fin 4, f i w z
  have hb : ContinuousOn b Q := continuousOn_finsetSum _ (fun i _ =>
    continuousOn_finsetSum _ (fun w _ => hSmooth i w))
  obtain ⟨M,hM⟩ := (hQ.image_of_continuousOn hb).bddAbove
  refine ⟨D * max M 0, mul_nonneg hD.le (le_max_right _ _), ?_⟩
  intro z hz
  apply (hBound T hT θ hθ read z hz).trans
  exact mul_le_mul_of_nonneg_left ((hM ⟨z.val,hz,rfl⟩).trans (le_max_left _ _)) hD.le

end JetsOnCompactCoverShells

section JetsOnCompactOrdinaryShells

set_option linter.style.haveILetI false in
private theorem physical_jets_and_volume_on_ordinary_shell
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (p m : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (a : P) (Q : Set (Model 4)), IsCompact Q → Q ⊆ AdjointTensorChartReadout.chartDomain E J a →
    let c := extChartAt (𝓡 4) a
    let W := c.source ∩ c ⁻¹' Q
    S.measure W < (∞ : ℝ≥0∞) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ q ∈ W,
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T m q‖ ≤ D := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hT a Q hQ hQU
  let c := extChartAt (𝓡 4) a
  let W := c.source ∩ c ⁻¹' Q
  have hQt : Q ⊆ c.target := fun x hx => (hQU hx).1
  constructor
  · have hm := PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a S.measure
      hGeom.volume Q hQ hQt
    have he : AEMeasurable c (S.measure.restrict W) :=
      (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
        (Measure.restrict_mono_set _ inter_subset_left)
    obtain ⟨lo,hi,_,_,_,_,hUpper⟩ := PhysicalChartL2Comparison.compact_measure_bounds g a Q hQ hQt
    have hv := congrArg (fun m : Measure (Model 4) => m univ) hm
    rw [Measure.map_apply_of_aemeasurable he MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at hv
    rw [hv]
    apply lt_of_le_of_lt (hUpper univ)
    rw [Measure.smul_apply,PhysicalChartL2Comparison.chartLebesgue_full_value,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ.measure_lt_top
  · let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let Tm := AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val S.nativeAdjoint T hT m
    let R := AdjointTensorChartReadout.localReadout E J g a b Tm
    have hTm := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g S.reference.val.val S.nativeAdjoint T hT m
    have hR := (AdjointTensorChartReadout.localReadout_smooth E J g a b Tm hTm).continuousOn.norm.mono hQU
    obtain ⟨D,hD⟩ := (hQ.image_of_continuousOn hR).bddAbove
    refine ⟨max D 0, le_max_right _ _,?_⟩
    intro q hq
    let x := c q
    have hx : x ∈ Q := hq.2
    have hxq : c.symm x = q := c.left_inv hq.1
    have hOld := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a b
      ASDDomains.coefficientBasis Tm x (hQU hx)
    have hLit := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      T m q (Tm q) (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g
        S.reference.val.val S.nativeAdjoint T hT m q).symm
    rw [hLit,one_smul,← hxq,← hOld]
    exact (hD ⟨x,hx,rfl⟩).trans (le_max_left _ _)

end JetsOnCompactOrdinaryShells

section AxisVolume
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

set_option linter.style.haveILetI false in
private theorem physical_volume_on_saturated_compact_axis_window
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hGeom : S.GeometryConditions) (s : Completion.Surface d) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let Φ := ASDGeometry.uniformizingMap G ν C
    ∀ (W : Set (Completion.Ambient d)) (Q : Set (Model 4)), IsOpen W → IsCompact Q →
      W ⊆ C.chart.target →
      (∀ z ∈ U, Φ z ∈ W → z ∈ Q) →
      S.measure ((Subtype.val : P → Completion.Ambient d) ⁻¹' W) < (∞ : ℝ≥0∞) := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro W Q hW hQ hWt hSat
  let C := (S.atlas.charts s).chart
  let U := ASDGeometry.uniformizingSource G ν C
  let Φ := ASDGeometry.uniformizingMap G ν C
  let Ω : Set P := Subtype.val ⁻¹' W
  let μ := S.measure
  by_cases hempty : Ω.Nonempty
  · obtain ⟨a,ha⟩ := hempty
    let O := ASDAdjoint.OffAxisSource (G := G) ν C
    let e := originalComplementAdaptedChart G C a
    let inc : O → Model 4 := Subtype.val
    let p := ASDAdjoint.coverPoint ν C
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
    let m := Measure.comap inc (volume : Measure (Model 4))
    have hO : IsOpen O := (S.atlas.charts s).offAxis_open
    have hΩopen : IsOpen Ω := hW.preimage
      (continuous_subtype_val : Continuous (Subtype.val : P → Completion.Ambient d))
    have hΩ : MeasurableSet Ω := hΩopen.measurableSet
    have hΩt : Ω ⊆ e.target := by
      change Ω ⊆ (originalComplementAdaptedChart G C a).target
      rw [original_complement_adapted_chart_target]
      exact fun q hq => hWt hq
    let cone (CC : ASDGeometry.AdaptedNormalChart G) : Prop :=
      let Z := ASDAdjoint.OffAxisSource (G := G) ν CC
      let io : Z → Model 4 := Subtype.val
      MeasurePreserving (ASDAdjoint.coverPoint ν CC)
        ((Measure.comap io volume).withDensity (fun z => ENNReal.ofReal (ρ (io z))))
        (μ.restrict (originalComplementAdaptedChart G CC a).target)
    have hMP₀ : cone (S.metricData.normalCharts s) :=
      (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
        S hGeom s a).2.1
    have hChart : C = S.metricData.normalCharts s := hGeom.atlasReduction.1 s
    have hMP : cone C := Eq.mpr (congrArg cone hChart) hMP₀
    have hMeasurePreserving : MeasurePreserving p (m.withDensity (fun z => ENNReal.ofReal (ρ (inc z))))
        (μ.restrict e.target) := hMP
    have hPre : p ⁻¹' Ω ⊆ inc ⁻¹' Q :=
      fun z hz => hSat z.val z.property.1 hz
    have hMeas : MeasurableSet (p ⁻¹' Ω) := hMeasurePreserving.measurable hΩ
    have hPreVol : m (p ⁻¹' Ω) < (∞ : ℝ≥0∞) := by
      change Measure.comap inc volume (p ⁻¹' Ω) < (∞ : ℝ≥0∞)
      have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hO.measurableSet
      rw [Measure.comap_apply inc hInc.injective (fun _ ht => hInc.measurableSet_image' ht) volume hMeas]
      exact (measure_mono (by rintro _ ⟨z,hz,rfl⟩; exact hPre hz)).trans_lt hQ.measure_lt_top
    obtain ⟨D,hD⟩ := (hQ.image_of_continuousOn
      (original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)).continuousOn).bddAbove
    have hBound : ∀ z ∈ p ⁻¹' Ω, ENNReal.ofReal (ρ (inc z)) ≤ ENNReal.ofReal D :=
      fun z hz => ENNReal.ofReal_le_ofReal (hD ⟨inc z,hPre hz,rfl⟩)
    have hmeasure := hMeasurePreserving.measure_preimage (s := Ω) hΩ.nullMeasurableSet
    rw [Measure.restrict_apply hΩ,inter_eq_left.mpr hΩt] at hmeasure
    change μ Ω < (∞ : ℝ≥0∞)
    rw [← hmeasure,withDensity_apply _ hMeas]
    refine lt_of_le_of_lt (setLIntegral_mono' hMeas hBound) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPreVol
  · change μ Ω < (∞ : ℝ≥0∞)
    rw [Set.not_nonempty_iff_eq_empty.mp hempty]
    simp

end AxisVolume

section FiniteOriginalCore
open CovariantSobolev

set_option linter.style.haveILetI false in
private theorem ambient_compact_smooth_lift_has_all_actual_finite_jets
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
    (p m : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
    (K₀ : Set (Completion.Ambient d)) (hK₀ : IsCompact K₀) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let jet := weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T m
    SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas p T →
    AEStronglyMeasurable jet S.measure →
    (∀ q : P, q.val ∉ K₀ → jet q = 0) →
    MemLp jet 2 S.measure := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  let M := Completion.Ambient d
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hT hOrb hMeas hZero
  let jet := weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) T m
  let i : P → M := Subtype.val
  let μ := S.measure
  obtain ⟨W,η,hWlf,hW,hCover,hηlf,hη,hSum,hNear⟩ :=
    OriginalASDAmbientHasOneCountableOrbifoldPartition.the_same_original_ambient_has_one_countable_locally_finite_orbifold_partition
      S hν hGeom (fun _ => ContinuousLinearEquiv.refl ℝ (Model 4))
      (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
  have hData (n : ℕ) : μ (i ⁻¹' W n) < (∞ : ℝ≥0∞) ∧
      ∃ R : ℝ, 0 ≤ R ∧ ∀ q : P, i q ∈ W n → ‖jet q‖ ≤ R := by
    rcases (hW n).2.2 with hEmpty|hRegular|hAxis
    · rw [hEmpty]
      exact ⟨by simp,⟨0,le_rfl,fun _ hq => hq.elim⟩⟩
    · obtain ⟨a,r,_,hr,hr₁,hShell,hImage,hCmp,hOmega,hWindow⟩ := hRegular
      let c := extChartAt (𝓡 4) a
      let coord : Model 4 → Model 4 := fun z => c a + z
      let Q := coord '' (Metric.closedBall (0 : Model 4) r)
      have hQ : IsCompact Q := (isCompact_closedBall _ _).image (continuous_const.add continuous_id)
      have hQU : Q ⊆ AdjointTensorChartReadout.chartDomain E J a := by
        rintro z ⟨x,hx,rfl⟩
        exact hShell hx
      obtain ⟨hM,R,hR,hB⟩ := physical_jets_and_volume_on_ordinary_shell S hGeom p m T hT a Q hQ hQU
      have hIn : i ⁻¹' W n ⊆ c.source ∩ c ⁻¹' Q := by
        intro q hq
        rw [hImage] at hq
        obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := hq
        have hqeq : c.symm (coord x) = q := Subtype.ext hy
        have hQx : coord x ∈ Q := ⟨x,Metric.ball_subset_closedBall hx,rfl⟩
        have hCt : coord x ∈ c.target := (hQU hQx).1
        rw [← hqeq]
        exact ⟨c.map_target hCt,by change c (c.symm (coord x)) ∈ Q; rwa [c.right_inv hCt]⟩
      exact ⟨(measure_mono hIn).trans_lt hM,⟨R,hR,fun q hq => hB q (hIn hq)⟩⟩
    · obtain ⟨s,r,_,hr,hr₁,hCenter,_,_,hShell,hImage,hCmp,hOmega,hSat,hsSat,hWindow⟩ := hAxis
      let C := S.atlas.charts s
      let Φ := ASDGeometry.uniformizingMap G ν C.chart
      let x₀ := C.chart.chart.symm (Completion.surfaceMap d s)
      let Q := Metric.closedBall x₀ r
      obtain ⟨θ,hθ,hRead,hDeck⟩ := hOrb s
      obtain ⟨R,hR,hB⟩ := same_native_jet_is_bounded_on_actual_cover_shell S hGeom s p m T θ Q
        (isCompact_closedBall _ _) hT hθ hRead hShell
      have hTarget : W n ⊆ C.chart.chart.target := by
        rw [hImage]
        rintro x ⟨z,hz,rfl⟩
        exact C.chart.chart.map_source (hShell (Metric.ball_subset_closedBall hz))
      have hSat' (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G ν C.chart)
          (hw : Φ z ∈ W n) : z ∈ Q := by
        rw [hImage] at hw
        exact Metric.ball_subset_closedBall ( (hSat z hz).1 hw)
      have hM := physical_volume_on_saturated_compact_axis_window S hGeom s (W n) Q
        (hW n).1 (isCompact_closedBall _ _) hTarget hSat'
      refine ⟨hM,⟨R,hR,?_⟩⟩
      intro q hq
      rw [hImage] at hq
      obtain ⟨z,hz,hzq⟩ := hq
      have hp : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart :=
        ⟨hShell (Metric.ball_subset_closedBall hz),hzq.symm ▸ q.property⟩
      let y : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hp⟩
      have hyq : ASDAdjoint.coverPoint ν C.chart y = q := Subtype.ext hzq
      exact hyq ▸ hB y (Metric.ball_subset_closedBall hz)
  apply memLp_of_compact_ambient_support i continuous_subtype_val μ jet hMeas K₀ hK₀ hZero W
    (fun n => (hW n).1) (by rw [hCover]; exact subset_univ _)
  · exact fun n => (hData n).1
  · exact fun n => (hData n).2

end FiniteOriginalCore

section ActualJetSupport
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

set_option linter.style.haveILetI false in
private theorem smoothJetTensor_eq_zero_on_open :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      {O : Set (ASDGeometry.Complement G)}, IsOpen O →
      (∀ x ∈ O, T x = 0) →
      ∀ (k : ℕ) (x : ASDGeometry.Complement G), x ∈ O →
        AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k x = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g A D p T hT O hO hZero k
  induction k with
  | zero => exact hZero
  | succ k ih =>
      intro x hx
      let S := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k
      have hS := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT k
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
      ext v
      let X : Fin (CovariantSobolev.tensorRank p k + 1) →
          CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
        fun i => FiberBundle.extend (Model 4) (v i)
      have hX (i : Fin (CovariantSobolev.tensorRank p k + 1)) :
          MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun y => (⟨y, X i y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x :=
        FiberBundle.mdifferentiableAt_extend ..
      have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val S hS x X hX
      have hXv : (fun i => X i x) = v := funext fun i => FiberBundle.extend_apply_self ..
      rw [hXv] at hStep
      rw [← hStep]
      simp only [CovariantSobolev.covariantStep, zero_apply]
      have hSec0 : D.val (fun y => S y (fun j => X j.succ y)) x (X 0 x) = 0 := by
        have hMD1 := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J S hS x
          (fun j => X j.succ) (fun j => hX j.succ)
        have hMD0 : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
            (fun y => (⟨y, (0 : ASDAdjoint.Fiber E y)⟩ :
              TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
          (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDAdjoint.AdjointModel)
            (E := ASDAdjoint.Fiber E) (n := ∞) ℝ).mdifferentiableAt (by simp)
        have hEq := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hMD1 hMD0 Filter.univ_mem
          (by
            filter_upwards [hO.mem_nhds hx] with y hy
            dsimp only [S]
            rw [ih y hy]
            rfl)
        rw [hEq]
        change D.val (0 : ASDAdjoint.Section E) x (X 0 x) = 0
        rw [D.val.isCovariantDerivativeOnUniv.zero]
        rfl
      have hSum0 : (∑ j : Fin (CovariantSobolev.tensorRank p k),
          S x (fun u => Function.update (fun j => X j.succ) j
            (CovariantSobolev.leviCivitaFormula g (X j.succ) (X 0)) u x)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        dsimp only [S]
        rw [ih x hx]
        rfl
      rw [hSec0, hSum0, sub_self]


end ActualJetSupport

set_option linter.style.haveILetI false in
theorem the_original_flat_end_reference_supplies_the_same_affine_curvature_and_equation_offset :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let Aref := S.reference;
  let Dref := S.nativeAdjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let normalConvention : Prop :=
    let D := S.metricData;
    letI := G.surfaceCharts;
    letI := G.surfaceManifold;
    let chartNormalFrame := fun (C : ASDGeometry.AdaptedNormalChart G)
        (p : Completion.Surface disk) (i : Fin 2) =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap disk p))
        (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩);
    let axisCoordinates := fun x : Model 2 =>
      x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1;
    let quarterTurn := fun v : Model 2 =>
      -(v 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1;
    let normalTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.normalProjection.comp
        ((fderiv ℝ (fun z => C'.chart.symm (C.chart z)) (axisCoordinates x)).comp
          ASDGeometry.normalInclusion);
    let baseTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.baseCoordinates (C'.chart.symm (C.chart (axisCoordinates x)));
    let positiveOrthogonal := fun A : Model 2 →L[ℝ] Model 2 =>
      (∀ v w, inner ℝ (A v) (A w) = inner ℝ v w) ∧
      let e := EuclideanSpace.basisFun (Fin 2) ℝ;
      (A (e 0)) 0 * (A (e 1)) 1 - (A (e 0)) 1 * (A (e 1)) 0 = 1;
    (∀ s : Completion.Surface disk,
      let C := D.normalCharts s;
      ∀ p : Completion.Surface disk, Completion.surfaceMap disk p ∈ C.chart.target →
      ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
        0 < G.surfaceOrientation.topForm p v →
        0 < G.ambientOrientation.topForm (Completion.surfaceMap disk p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 1),
            chartNormalFrame C p 0, chartNormalFrame C p 1]) ∧
    (∀ s t : Completion.Surface disk, ∀ x : Model 2,
      axisCoordinates x ∈ (D.normalCharts s).chart.source →
      (D.normalCharts s).chart (axisCoordinates x) ∈ (D.normalCharts t).chart.target →
      let A := normalTransition (D.normalCharts s) (D.normalCharts t);
      let b := baseTransition (D.normalCharts s) (D.normalCharts t);
      positiveOrthogonal (A x) ∧ ∀ v w : Model 2,
        (fderiv ℝ A x v) w +
          (D.normalConnections t (b x) (fderiv ℝ b x v)) • quarterTurn (A x w) =
        (D.normalConnections s x v) • A x (quarterTurn w));
  0 < ν → S.GeometryConditions → normalConvention →
  S.BoundaryIsFlat →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := M);
  let FiberMap := F →L[ℝ] F;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : M,
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  let AC := ASDClosedGraph.ConnectionCore E J S.atlas g μ Aref Dref S.order;
  let BC := ASDClosedGraph.EquationCore E J S.atlas g μ Aref Dref S.order;
  let V2 := ASDClosedGraph.TwoForm E;
  ∃ (Fref : V2) (bref : BC),
    ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref ∧
    (∀ F' : V2, ASDClosedGraph.CurvatureRepresents E Aref.val.val F' → F' = Fref) ∧
    (∀ (side : Bool) (p : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
        Fref (ASDGeometry.endPoint G side p hp) = 0) ∧
    (∀ q, bref.val.val q = (ASDClosedGraph.selfDualPart E g Fref q).toContinuousMultilinearMap) ∧
    ∀ a : AC,
      ∃ Fa : V2,
        ASDClosedGraph.CurvatureRepresents E
          (ASDClosedGraph.coreConnection E J S.atlas g μ Aref Dref S.order (fun _ => 1) a) Fa ∧
        (∀ F' : V2, ASDClosedGraph.CurvatureRepresents E
            (ASDClosedGraph.coreConnection E J S.atlas g μ Aref Dref S.order (fun _ => 1) a) F' →
          F' = Fa) ∧
        ∀ (q : M) (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q),
          let va := a.val.val q;
          let da := CovariantSobolev.jetAt F (V := W) g Dref.val a.val.val 1 q;
          ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![X,Y]) s =
            ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![X,Y]) s +
            ASDAdjoint.AdjointFiber.toEnd _ (da ![X,Y] - da ![Y,X]) s +
            ASDAdjoint.AdjointFiber.toEnd _ (va ![X])
              (ASDAdjoint.AdjointFiber.toEnd _ (va ![Y]) s) -
            ASDAdjoint.AdjointFiber.toEnd _ (va ![Y])
              (ASDAdjoint.AdjointFiber.toEnd _ (va ![X]) s) := by
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hν hGeom hNormal hFlat hBorel
  obtain ⟨Fref,hFref,hFUnique,hAffine⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  have hFlatEnd := original_reference_vanishes_at_flat_ends E S.boundary A hFlat hGeom.ends Fref hFref
  let T : ASDAdjoint.CovariantTensor E 2 :=
    fun q => (ASDClosedGraph.selfDualPart E g Fref q).toContinuousMultilinearMap
  have hFOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2
      (fun q => (Fref q).toContinuousMultilinearMap) := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨B,gc,hB,hMetric,_⟩ :=
      OriginalASDDataToCoulombQuotient.same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
    obtain ⟨θ,hθ,_,hRead⟩ := original_curvature_has_smooth_cover_lift E J g gc A D Fref hFref C B hB hMetric
    exact smooth_native_cover_read_is_actual_deck_equivariant E C 2
      (fun q => (Fref q).toContinuousMultilinearMap) θ hθ hRead
  obtain ⟨_,hNativeHodge,hOrbifoldHodge⟩ :=
    OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms S hν hGeom Fref
  have hT := hNativeHodge (actual_reference_curvature_is_smooth E J A Fref hFref)
  have hOrb := hOrbifoldHodge hFOrb
  let C₀ := boundedBody disk
  have hC₀ : IsCompact C₀ := boundedBody_isCompact disk
  let O : Set P := (Subtype.val : P → Completion.Ambient disk) ⁻¹' C₀ᶜ
  have hO : IsOpen O := hC₀.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hZero : ∀ q ∈ O, T q = 0 := by
    intro q hq
    obtain ⟨side,p,ht,hEq⟩ := point_outside_boundedBody_on_long_end disk q.val hq
    have hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk) := by
      rw [hEq]
      exact q.property
    have hqp : ASDGeometry.endPoint G side p hp = q := Subtype.ext hEq
    have hFq := hFlatEnd side p ht hp
    rw [hqp] at hFq
    have hEval (w : Fin 2 → TangentSpace (𝓡 4) q) : Fref q w = 0 :=
      DFunLike.congr_fun hFq w
    have hRaised (i j : Fin 4) : ASDGeometry.raisedCoefficient G g q (Fref q) i j = 0 := by
      unfold ASDGeometry.raisedCoefficient
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro l _
      rw [hEval, smul_zero]
    have hH : ASDGeometry.hodgeAt G g q (Fref q) = 0 := by
      unfold ASDGeometry.hodgeAt
      apply Finset.sum_eq_zero
      intro i _
      rw [hRaised]
      apply ContinuousAlternatingMap.ext
      intro v
      change (ASDGeometry.twoFormBasis G q i v) •
        (ASDGeometry.volumeCoefficient G g q • (0 : ASDAdjoint.Fiber E q)) = 0
      rw [smul_zero, smul_zero]
    change ((1 / 2 : ℝ) • (Fref q + ASDGeometry.hodgeAt G g q (Fref q))).toContinuousMultilinearMap = 0
    rw [hH, hFq, add_zero]
    apply ContinuousMultilinearMap.ext
    intro v
    change (1 / 2 : ℝ) • (0 : ASDAdjoint.Fiber E q) = 0
    exact smul_zero _
  have hL2 (j : Fin (S.order - 2 + 1)) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val) 2 μ := by
    have hMeas :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S (fun a => (hBorel a).1) (fun a => (hBorel a).2.2.2) 2 T hT
        (fun _ => 1) measurable_const j.val
    let Y := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 j.val
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    apply ambient_compact_smooth_lift_has_all_actual_finite_jets S hν hGeom 2 j.val T C₀ hC₀
      hT hOrb hMeas.aestronglyMeasurable
    intro q hq
    let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val D T hT j.val
    have hZ := smoothJetTensor_eq_zero_on_open E J g A.val.val D T hT hO hZero j.val q hq
    have hR := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T j.val q (Tj q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A.val.val D T hT j.val q).symm
    rw [hR,one_smul,show Tj q = 0 from hZ]
    exact map_zero _
  let b : ASDClosedGraph.EquationCore E J S.atlas g μ A D S.order := ⟨⟨T,hT,hL2⟩,hOrb⟩
  refine ⟨Fref,b,hFref,hFUnique,hFlatEnd,(fun _ => rfl),?_⟩
  intro a
  have ha := a.val.property.1
  obtain ⟨Fa,hFa,hPoint⟩ := actual_affine_curvature_representation.{u,0} E J g A D
    Fref a.val.val ha (hAffine a.val.val ha)
  have hDiff :
      ASDClosedGraph.coreDifference E J S.atlas g μ A D S.order (fun _ => 1) a = a.val.val := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    change (1 : ℝ) • (a.val.val q) v = (a.val.val q) v
    exact one_smul ℝ _
  have hConnection :
      ASDClosedGraph.coreConnection E J S.atlas g μ A D S.order (fun _ => 1) a =
      ASDAdjoint.addToConnection E A.val.val a.val.val := by
    unfold ASDClosedGraph.coreConnection
    rw [hDiff]
  rw [hConnection]
  exact ⟨Fa,hFa,fun F' hf => curvature_unique E _ F' Fa hf hFa,hPoint⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
