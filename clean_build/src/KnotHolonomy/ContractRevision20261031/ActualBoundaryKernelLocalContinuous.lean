import KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelOrdinaryContinuous
import KnotHolonomy.ContractRevision20261031.ActualOrdinaryContinuousTensorAssembly
import KnotHolonomy.ContractRevision20261031.NativeContinuousOneFormReadout
import KnotHolonomy.ContractRevision20261031.FixedContinuousProductSlice

/-!
At an arbitrary point of the ORIGINAL boundary complement, descend the
SAME signed-suspension H3 representative through the original end readout.
The open spatial/time rectangle is chosen before eta. Product-measure AE
and one internally chosen good time give a continuous representative of
the original boundary L2 class on that spatial neighbourhood. There is
no preassigned L2 trace, no new regularity premise, and no normal-atlas
coverage assertion away from the singular surface.
SOURCE_ONLY until exact native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelLocalContinuous
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeEndParameterGeometry
open NativeProductEndSmoothOneForm
open NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualEndSmoothTestReadout ActualSignedOrdinaryFiniteFlux
open ActualBoundaryKernelOrdinaryContinuous ActualOrdinaryContinuousTensorAssembly
open NativeContinuousOneFormReadout FixedContinuousProductSlice

theorem nativeEndTailTimeMeasure_open_pos
    (V : Set Completion.PositiveTime) (hV : IsOpen V)
    (hVtail : ∀ t ∈ V, (1 : ℝ) < t.val) (hne : V.Nonempty) :
    nativeEndTailTimeMeasure V ≠ 0 := by
  let e := Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal
  let A := (Subtype.val : Completion.PositiveTime → ℝ) '' V
  have hA : IsOpen A := e.isOpenMap V hV
  have hAt : A ⊆ Ioi (1 : ℝ) := by
    rintro t ⟨u,hu,rfl⟩
    exact hVtail u hu
  have hmass : (volume : Measure ℝ) A = nativeEndTailTimeMeasure V := by
    calc
      (volume : Measure ℝ) A = ((volume : Measure ℝ).restrict (Ioi 1)) A := by
        rw [Measure.restrict_apply hA.measurableSet,inter_eq_left.mpr hAt]
      _ = Measure.map (Subtype.val : Completion.PositiveTime → ℝ) nativeEndTailTimeMeasure A := by
        rw [nativeEndTailTimeMeasure_map]
      _ = nativeEndTailTimeMeasure V := by
        calc
          _ = nativeEndTailTimeMeasure ((Subtype.val : Completion.PositiveTime → ℝ) ⁻¹' A) :=
            e.measurableEmbedding.map_apply nativeEndTailTimeMeasure A
          _ = nativeEndTailTimeMeasure V :=
            congrArg nativeEndTailTimeMeasure (preimage_image_eq V Subtype.val_injective)
  rw [← hmass]
  exact hA.measure_ne_zero volume (hne.image _)

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

private theorem actualSignedTestReadout_congr_at
    (circle0 : Circle) (side : Bool) (sign : ℝ)
    (T U : CovariantTensor S.bundle 1) (p : NativeEndProduct K side)
    (h : T (nativeProductEndPoint S.completion side p) =
      U (nativeProductEndPoint S.completion side p)) :
    actualEndSignedTestReadout S.bundle nu circle0 sign side T p =
      actualEndSignedTestReadout S.bundle nu circle0 sign side U p := by
  unfold actualEndSignedTestReadout oneFormLinear
  rw [h]

theorem exists_actualBoundaryKernel_local_continuous
    (circle0 : Circle) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    ∃ U : Set (KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)),
      IsOpen U ∧ p ∈ U ∧
      ∀ eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
        eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
          (S.boundary side).property.1 (S.boundary side).property.2).ker →
        ∃ g : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) → RealForm,
          ContinuousOn g U ∧ (fun x => eta x)
            =ᵐ[(patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).restrict U] g := by
  let t0 : Completion.PositiveTime := ⟨2,by change (0 : ℝ) < 2; norm_num⟩
  let f := nativeProductEndPoint S.completion side
  let q := f (p,t0)
  let anchor : physicalEndOpen S.completion side := ⟨q,⟨(p.val,t0),rfl⟩⟩
  have hqtail : q ∈ actualPhysicalTailSet S side :=
    ⟨(p,t0),by change (1 : ℝ) < 2; norm_num,rfl⟩
  obtain ⟨chi,chiTime,hchi,hcompact,hsupport,hderiv,hctime,Q,hQ,hqQ,hQc,hplateau,hkernel⟩ :=
    exists_actualBoundaryKernel_ordinary_continuous S hS circle0 side anchor q hqtail
  let A : Set (ASDGeometry.Complement S.completion) :=
    (extChartAt (𝓡 4) q).source ∩ (extChartAt (𝓡 4) q) ⁻¹' Q
  have hA : IsOpen A :=
    (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q) hQ
  let W : Set (NativeEndProduct K side) := f ⁻¹' A
  have hf : Continuous f := (nativeProductEndPoint_contMDiff S.completion side).continuous
  have hW : IsOpen W := hA.preimage hf
  have hpW : (p,t0) ∈ W := ⟨mem_extChartAt_source q,hqQ⟩
  have hb (r : NativeEndProduct K side) (hr : r ∈ W) : f r ∈
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q := by
    refine ⟨hr.1,?_⟩
    have hh := (hQc hr.2).2
    simpa only [Set.mem_preimage,(extChartAt (𝓡 4) q).left_inv hr.1] using hh
  have hz (r : NativeEndProduct K side) (hr : r ∈ W) : extChartAt (𝓡 4) q (f r) ∈ Q := hr.2
  have htime (r : NativeEndProduct K side) (hr : r ∈ W) :
      (1 : ℝ) < r.2.val ∧ chi r.2.val = 1 ∧ chiTime r.2.val = 0 := by
    obtain ⟨r',ht,hbase,hone,hzero⟩ := hplateau (extChartAt (𝓡 4) q (f r)) hr.2
    have he : r' = r := (nativeProductEndPoint_isOpenEmbedding S.completion side).injective
      (hbase.trans ((extChartAt (𝓡 4) q).left_inv hr.1))
    simpa only [he] using (show (1 : ℝ) < r'.2.val ∧
      chi r'.2.val = 1 ∧ chiTime r'.2.val = 0 from ⟨ht,hone,hzero⟩)
  obtain ⟨U,V,hU,hV,hpU,htV,hUV⟩ := isOpen_prod_iff.mp hW p t0 hpW
  have hVtail : ∀ t ∈ V, (1 : ℝ) < t.val :=
    fun t ht => (htime (p,t) (hUV ⟨hpU,ht⟩)).1
  have hVpos := nativeEndTailTimeMeasure_open_pos V hV hVtail ⟨t0,htV⟩
  refine ⟨U,hU,hpU,?_⟩
  intro eta heta
  let sign : ℝ := if side then 1 else -1
  have hsign : sign*sign=1 := by dsimp only [sign]; cases side <;> norm_num
  let T := actualSignedBoundarySuspension S sign circle0 side anchor eta chi
  obtain ⟨g,hgc,hga⟩ := (hkernel eta heta).2
  have hz0 : extChartAt (𝓡 4) q q ∈ (extChartAt (𝓡 4) q).target := (hQc hqQ).1
  obtain ⟨c,hcc,hca⟩ := exists_actualOrdinaryContinuousModel S q
    (extChartAt (𝓡 4) q q) hz0 Q hQ hQc T g hgc hga
  let T0 : CovariantTensor S.bundle 1 :=
    nativeFixedChartTensorAssembly AdjointModel (V := Fiber S.bundle) q c
  let F : NativeEndProduct K side → RealForm :=
    actualEndSignedTestReadout S.bundle nu circle0 sign side T0
  have hFc : ContinuousOn F W := actualEndSignedAssemblyReadout_continuousOn
    S hS circle0 side anchor sign q Q c hcc W hb hz
  have hphys := actualFixedChartTensorAssembly_local_ae S hS q Q hQ hQc T c hca
  have hm := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume circle0 side
  have hprod : ∀ᵐ r ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      r ∈ U ×ˢ V → F r = eta r.1 := by
    filter_upwards [hm.quasiMeasurePreserving.ae (ae_restrict_of_ae hphys)] with r hr hrUV
    have hrW := hUV hrUV
    have he : T0 (f r) = T (f r) := hr ⟨hb r hrW,hz r hrW⟩
    calc
      F r = actualEndSignedTestReadout S.bundle nu circle0 sign side T r :=
        actualSignedTestReadout_congr_at S circle0 side sign T0 T r he
      _ = chi r.2.val • eta r.1 :=
        actualSignedBoundarySuspension_readback S hS sign hsign circle0 side anchor eta chi r
          (htime r hrW).1
      _ = eta r.1 := by rw [(htime r hrW).2.1,one_smul]
  exact exists_continuous_spatial_representative
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure
    U hU.measurableSet V hVpos (fun x => eta x) F (hFc.mono hUV) hprod

#print axioms nativeEndTailTimeMeasure_open_pos
#print axioms actualSignedTestReadout_congr_at
#print axioms exists_actualBoundaryKernel_local_continuous
end KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelLocalContinuous
end
