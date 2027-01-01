import P040ProductPositiveCharts
import P040ReusePD05DG06OriginalTimeFirstProductConsumer

universe uRaw36

/-! The independent positive product-support class is selected from the
original PD05 finite rectangle family, before any Thom cap calculation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
open Set Function Filter Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 GC03 GC07 GC11 DG01 DG01.RationalCap PD07Reentry1056
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : ChartedSpace DoubleCoordinates (ActualAuxiliaryDouble x d n hn) :=
  (actualGC01Data x d n hn).atlas
local instance : IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
  P040DG03.originalDoubleManifold x d n hn
local instance : CompactSpace (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_compact x d n hn
local instance : T2Space (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_hausdorff x d n hn

def nativeGeneratorIndex : ActualAuxiliaryDouble x d n hn → ActualDoubleGenerator x d n hn :=
  Classical.choose (PD11.originalPhysicalOrientation x d n hn).1

theorem nativeGeneratorIndex_eq (p : ActualAuxiliaryDouble x d n hn) :
    PD11.originalPhysicalGenerators x d n hn (nativeGeneratorIndex x d n hn p) =
      chartAt DoubleCoordinates p :=
  Classical.choose_spec (PD11.originalPhysicalOrientation x d n hn).1 p

theorem nativeGeneratorIndex_mem (p : ActualAuxiliaryDouble x d n hn) :
    p ∈ (PD11.originalPhysicalGenerators x d n hn (nativeGeneratorIndex x d n hn p)).source := by
  rw [nativeGeneratorIndex_eq]
  exact mem_chart_source DoubleCoordinates p

theorem originalGeneratorIndex_mem (p : ActualAuxiliaryDouble x d n hn) :
    p ∈ (PD11.originalPhysicalGenerators x d n hn (PD11.originalPhysicalChartIndex x d n hn p)).source :=
  (PD11.originalPhysicalChartCenters x d n hn p).1.1

def nativePositiveProductChart := indexedProductChart x d n hn
  (PD11.originalPhysicalGenerators x d n hn) (PD11.originalPhysicalOrientation x d n hn)
  (nativeGeneratorIndex x d n hn)

theorem nativePositiveProductChart_mem
    (p : ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn) :
    p ∈ (nativePositiveProductChart x d n hn p).source :=
  indexedProductChart_mem x d n hn _ _ _ (nativeGeneratorIndex_mem x d n hn) p

theorem nativeProductOrientation_original :
    PD05.primitivePointOrientation 8 PD04.literalEightClass
      (nativePositiveProductChart x d n hn) (nativePositiveProductChart_mem x d n hn) =
    PD05.primitivePointOrientation 8 PD04.literalEightClass
      (DG07.originalPositiveProductChart x d n hn) (DG07.originalPositiveProductChart_mem x d n hn) :=
  indexedProduct_orientation_independent x d n hn
    (PD11.originalPhysicalGenerators x d n hn) (PD11.originalPhysicalOrientation x d n hn)
    (nativeGeneratorIndex x d n hn) (PD11.originalPhysicalChartIndex x d n hn)
    (nativeGeneratorIndex_mem x d n hn) (originalGeneratorIndex_mem x d n hn)

theorem nativeCalibrationWindow (p : ActualAuxiliaryDouble x d n hn) :
    ∃ (W : Set (ActualAuxiliaryDouble x d n hn))
      (R : DoubleCoordinates →L[ℝ] DoubleCoordinates),
      IsOpen W ∧ p ∈ W ∧ ∀ y ∈ W,
        0 < R.det * actualDoubleGeneratorCalibration x d n hn (nativeGeneratorIndex x d n hn p)
          (PD11.originalPhysicalGenerators x d n hn (nativeGeneratorIndex x d n hn p) y) := by
  let i := nativeGeneratorIndex x d n hn p
  let c := PD11.originalPhysicalGenerators x d n hn i
  let a := actualDoubleGeneratorCalibration x d n hn i (c p)
  have hc : p ∈ c.source := nativeGeneratorIndex_mem x d n hn p
  have he := (PD11.originalPhysicalOrientation x d n hn).2.2.1 i (c p) (c.map_source hc)
  have hf := (c.continuousOn.continuousAt (c.open_source.mem_nhds hc)).tendsto.eventually he
  obtain ⟨W,hW,ho,hp⟩ := mem_nhds_iff.mp hf
  let R := PD05.actualPointOrientationCorrectionIso a
    ((PD11.originalPhysicalOrientation x d n hn).2.1 i (c p))
  refine ⟨W,R.toContinuousLinearMap,ho,hp,?_⟩
  intro y hy
  rw [hW hy]
  exact PD05.actualPointOrientationCorrection_det_pos a
    ((PD11.originalPhysicalOrientation x d n hn).2.1 i (c p))

theorem nativeCalibrationWindows :
    ∃ (W : ActualAuxiliaryDouble x d n hn → Set (ActualAuxiliaryDouble x d n hn))
      (R : ActualAuxiliaryDouble x d n hn → DoubleCoordinates →L[ℝ] DoubleCoordinates),
      (∀ p, IsOpen (W p)) ∧ (∀ p, p ∈ W p) ∧ ∀ p y, y ∈ W p →
        0 < (R p).det * actualDoubleGeneratorCalibration x d n hn (nativeGeneratorIndex x d n hn p)
          (PD11.originalPhysicalGenerators x d n hn (nativeGeneratorIndex x d n hn p) y) := by
  choose W R ho hp hs using nativeCalibrationWindow x d n hn
  exact ⟨W,R,ho,hp,hs⟩

theorem primitiveOrientation_congr {Y E : Type} [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (μ : DifferentialGeometry.Topology.integralLocalHomology k (0:E))
    (a b : Y → OpenPartialHomeomorph Y E) (ac : ∀p, p ∈ (a p).source)
    (bc : ∀p, p ∈ (b p).source) (h : a = b) :
    PD05.primitivePointOrientation k μ a ac = PD05.primitivePointOrientation k μ b bc := by
  subst b
  rfl

theorem originalPositiveSupportFamily
    (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (K O : Set (ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn))
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ L : Set (ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn),
      K ⊆ interior L ∧ IsCompact L ∧ L ⊆ O ∧
      Subsingleton (PD05.supportH 9 L) ∧ PD05.allPointRestrictionInjective 8 L ∧
      ∃ z : PD05.supportH 8 L,
        PD05.positiveReadback (X := ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn) 8 (PD05.primitivePointOrientation 8 PD04.literalEightClass
          (DG07.originalPositiveProductChart x d n hn) (DG07.originalPositiveProductChart_mem x d n hn)) z := by
  classical
  obtain ⟨W,R,wo,wp,sg⟩ := nativeCalibrationWindows x d n hn
  let G := PD11.originalPhysicalGenerators x d n hn
  let law := PD11.originalPhysicalOrientation x d n hn
  let J := nativeGeneratorIndex x d n hn
  let Lc : DoubleCoordinates ≃L[ℝ] Coord 4 :=
    tangentNormalSplit4.symm.trans (EuclideanSpace.equiv (Fin 4) ℝ)
  let D := P040DG03.originalTubeMetric x d n hn raw
  have h := PD05.actual_PD05_DG06_originalTimeFirst_eight_readback x d n hn
    G law J (nativeGeneratorIndex_eq x d n hn)
    D.metric D.metric_smooth D.metric_symm D.metric_pos Lc K O hK hO hKO W wo wp R sg
  dsimp only at h
  obtain ⟨P,Q,s,fit,ki,kc,cl,h9,h8,z,hz,_⟩ := h
  refine ⟨_,ki,kc,subset_closure.trans cl,h9,h8,z,?_⟩
  rw [←nativeProductOrientation_original x d n hn]
  let a₀ := fun p : ActualAuxiliaryDouble x d n hn =>
    PD05.signedNativePointChart (G (J p))
      (actualDoubleGeneratorCalibration x d n hn (J p) (G (J p) p)) (law.2.1 _ _)
  have he : nativePositiveProductChart x d n hn =
      fun p => PD05.convertChartModel PD06.timeFirstDoubleEight ((a₀ p.1).prod (a₀ p.2)) := by
    funext p
    exact product_convert_timeFirst x d n hn (a₀ p.1) (a₀ p.2)
  let a := fun p : ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn =>
    PD05.convertChartModel PD06.timeFirstDoubleEight ((a₀ p.1).prod (a₀ p.2))
  have ac : ∀p, p ∈ (a p).source := by
    intro p
    exact ⟨⟨⟨nativeGeneratorIndex_mem x d n hn p.1,trivial⟩,
      ⟨nativeGeneratorIndex_mem x d n hn p.2,trivial⟩⟩,trivial⟩
  have heo := primitiveOrientation_congr 8 PD04.literalEightClass
    (nativePositiveProductChart x d n hn) a (nativePositiveProductChart_mem x d n hn) ac he
  rw [heo]
  exact hz

#print axioms originalPositiveSupportFamily
#print axioms nativeProductOrientation_original
#print axioms nativeCalibrationWindows
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
