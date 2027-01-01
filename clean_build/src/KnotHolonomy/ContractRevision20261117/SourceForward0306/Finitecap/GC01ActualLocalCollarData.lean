import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01InverseClockSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SpecifiedCompactTube
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarNativeClock
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Strengthened producer retaining the SAME actual native vector-field/flow
readback for later gluing. Earlier frozen inverse result is not altered.
Actual original local collar coordinates and their inverse are smooth
on the positive halfspace. The inverse regularity is proved by the SAME
clock and signed-time flow, not assumed as an ambient C-infinity extension. -/
theorem actualBoundary_local_smooth_inverse_with_native_flow (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
    ∃ v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ∃ K : NNReal, ∃ hv : LipschitzWith K v, ∃ a : ℝ, 0 < a ∧
        ContDiff ℝ 1 v ∧
        (∀ᶠ z in nhdsWithin q (range I), v z = actualInwardEuclideanChartVector x d n hn p z) ∧
        ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) × ℝ => ODE.globalSolution v hv z.1 z.2)
          ({y | y ∈ range I ∧ dist y q < a} ×ˢ Set.Ico 0 a) ∧
        (∀ y ∈ range I, dist y q < a → ∀ t ∈ Set.Ico 0 a,
          ODE.globalSolution v hv y t ∈ range I ∧
          I.symm (ODE.globalSolution v hv y t) ∈ actualInwardChartDomain x d n hn p ∧
          v (ODE.globalSolution v hv y t) =
            actualInwardEuclideanChartVector x d n hn p (ODE.globalSolution v hv y t) ∧
          (0 < t → 0 < (ODE.globalSolution v hv y t).ofLp 0)) ∧
        ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
          (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = collarCoordinateFlow4 v hv ∧
          q ∈ e.source ∧ q ∈ e.target ∧
          (∀ z ∈ e.source, (0 ≤ (e z).ofLp 0 ↔ 0 ≤ z.ofLp 0) ∧
            ((e z).ofLp 0 = 0 ↔ z.ofLp 0 = 0)) ∧
          MapsTo e (e.source ∩ positiveHalf4) (extChartAt I p).target ∧
          ContDiffOn ℝ ∞ (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
            (e.source ∩ positiveHalf4) ∧
          ContDiffOn ℝ ∞ (e.symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
            (e.target ∩ positiveHalf4) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let q := I ((chartAt (EuclideanHalfSpace 4) p) p)
  obtain ⟨v,K,hv,a,ha,hv1,hnear,hsmooth,hbox⟩ :=
    actualBoundary_smooth_positive_flow_box_with_global_C1 x d n hn p hp
  obtain ⟨δ,hδ,hδa,C,hC,hstay,hext⟩ := actualSpecifiedFlow_compact_tube x d n hn p hp
    v K hv hv1 hnear a ha (fun y hy hd t ht => (hbox y hy hd t ht).1)
  have hzero : q.ofLp 0 = 0 := by
    have hb := (ModelWithCorners.isBoundaryPoint_iff).mp ((actualBoundary_model_readback x d n hn p).mp hp)
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    exact hb.symm
  have hqI : q ∈ range I := ⟨(chartAt (EuclideanHalfSpace 4) p) p,rfl⟩
  have hsame : v q = actualInwardEuclideanChartVector x d n hn p q :=
    mem_of_mem_nhdsWithin (a := q) (s := range I)
      (t := {z | v z = actualInwardEuclideanChartVector x d n hn p z}) hqI hnear
  have hvpos : 0 < (v q).ofLp 0 := by
    rw [hsame]
    exact actualInwardEuclideanChartVector_center_normal_pos x d n hn p hp
  obtain ⟨H,hH,hqH,hqHt,hHsign,hHinv⟩ :=
    collarCoordinateFlow4_positiveLocalInverse v hv hv1 q hzero hvpos
  let V : Set (EuclideanSpace ℝ (Fin 4)) :=
    {z | dist (z - normalProjection4 z) q < δ} ∩ {z | |z.ofLp 0| < δ}
  have hV : IsOpen V :=
    (isOpen_lt ((continuous_id.sub normalProjection4.continuous).dist continuous_const)
      continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 4)).continuous.abs continuous_const)
  have hP : normalProjection4 q = 0 := by
    change q.ofLp 0 • normalUnit4 = 0
    rw [hzero,zero_smul]
  have hqV : q ∈ V := by
    change dist (q - normalProjection4 q) q < δ ∧ |q.ofLp 0| < δ
    simpa only [hP,hzero,sub_zero,dist_self,abs_zero] using And.intro hδ hδ
  let e := H.restr V
  have he : (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      collarCoordinateFlow4 v hv := hH
  have hsource : q ∈ e.source := by
    rw [H.restr_source,hV.interior_eq]
    exact ⟨hqH,hqV⟩
  have hfix : e q = q := by
    rw [he]
    simp only [collarCoordinateFlow4,hP,hzero,sub_zero,ODE.globalSolution_zero]
  have htarget : q ∈ e.target := by
    rw [←hfix]
    exact e.map_source hsource
  have hsign : ∀ z ∈ e.source, (0 ≤ (e z).ofLp 0 ↔ 0 ≤ z.ofLp 0) ∧
      ((e z).ofLp 0 = 0 ↔ z.ofLp 0 = 0) := by
    intro z hz
    rw [H.restr_source,hV.interior_eq] at hz
    exact hHsign z hz.1
  have hbounds : ∀ z ∈ e.source ∩ positiveHalf4,
      dist (z - normalProjection4 z) q < δ ∧ z.ofLp 0 ∈ Set.Ico 0 δ := by
    intro z hz
    have hvz := hz.1
    rw [H.restr_source,hV.interior_eq] at hvz
    refine ⟨hvz.2.1,?_,?_⟩
    · exact hz.2
    · exact lt_of_le_of_lt (le_abs_self _) hvz.2.2
  have hbase : ∀ z : EuclideanSpace ℝ (Fin 4), z - normalProjection4 z ∈ range I := by
    intro z
    have h0 : (z - normalProjection4 z).ofLp 0 = 0 := by
      change z.ofLp 0 - (normalProjection4 z).ofLp 0 = 0
      rw [normalProjection4_zero_coordinate,sub_self]
    exact ⟨⟨_,h0.ge⟩,rfl⟩
  have hmap : MapsTo e (e.source ∩ positiveHalf4) (extChartAt I p).target := by
    intro z hz
    have hb := hbounds z hz
    have hh := hbox (z-normalProjection4 z) (hbase z) (lt_of_lt_of_le hb.1 hδa) (z.ofLp 0)
      ⟨hb.2.1,lt_of_lt_of_le hb.2.2 hδa⟩
    rw [he]
    have hpos : 0 ≤ (collarCoordinateFlow4 v hv z).ofLp 0 := by
      rcases hh.1 with ⟨u,hu⟩
      change 0 ≤ (ODE.globalSolution v hv (z - normalProjection4 z) (z.ofLp 0)).ofLp 0
      exact hu ▸ u.property
    exact ⟨hpos,hh.2.1.1⟩
  have hinvpos : ∀ z ∈ e.target ∩ positiveHalf4, e.symm z ∈ e.source ∩ positiveHalf4 := by
    intro z hz
    have hb := hsign (e.symm z) (e.map_target hz.1)
    rw [e.right_inv hz.1] at hb
    exact ⟨e.map_target hz.1,hb.1.mp hz.2⟩
  have htchart : e.target ∩ positiveHalf4 ⊆ (extChartAt I p).target := by
    intro z hz
    have h := hmap (hinvpos z hz)
    rw [e.right_inv hz.1] at h
    exact h
  let r := actualBoundaryDefiningCandidate x d n hn ∘ (extChartAt I p).symm
  have hr : ContDiffOn ℝ ∞ r (e.target ∩ positiveHalf4) :=
    (actualChartDefiner_smoothOn x d n hn p).mono htchart
  have hclock : ∀ z ∈ e.target ∩ positiveHalf4, r z = (e.symm z).ofLp 0 := by
    intro z hz
    have hb := hbounds (e.symm z) (hinvpos z hz)
    have h := actualCollarCoordinate_native_clock x d n hn p v K hv a ha
      (fun y hy hd t ht => ⟨(hbox y hy hd t ht).1,(hbox y hy hd t ht).2.1,
        (hbox y hy hd t ht).2.2.1⟩)
      (e.symm z) (lt_of_lt_of_le hb.1 hδa) ⟨hb.2.1,lt_of_lt_of_le hb.2.2 hδa⟩
    rw [←he,e.right_inv hz.1] at h
    exact h
  have hreverse : ∀ z ∈ e.target ∩ positiveHalf4,
      ∀ s ∈ Set.Icc (min 0 (-r z)) (max 0 (-r z)), ODE.globalSolution v hv z s ∈ C := by
    intro z hz s hs
    have hb := hbounds (e.symm z) (hinvpos z hz)
    rw [hclock z hz] at hs
    rw [min_eq_right (neg_nonpos.mpr hb.2.1),max_eq_left (neg_nonpos.mpr hb.2.1)] at hs
    have hy : z = ODE.globalSolution v hv
        (e.symm z - normalProjection4 (e.symm z)) ((e.symm z).ofLp 0) := by
      calc
        z = e (e.symm z) := (e.right_inv hz.1).symm
        _ = _ := congrFun he (e.symm z)
    rw [hy,globalFlow_reverse_segment]
    apply hstay _ (hbase (e.symm z)) hb.1
    constructor <;> linarith [hs.1,hs.2,hb.2.2]
  refine ⟨v,K,hv,a,ha,hv1,hnear,hsmooth,hbox,e,he,hsource,htarget,hsign,hmap,?_,?_⟩
  · rw [he]
    apply hsmooth.comp collarStartTime4.contDiff.contDiffOn
    intro z hz
    have hb := hbounds z hz
    exact ⟨⟨hbase z,lt_of_lt_of_le hb.1 hδa⟩,hb.2.1,lt_of_lt_of_le hb.2.2 hδa⟩
  · exact collarInverse_smoothOn_of_clock_tube v hv e he C (e.target ∩ positiveHalf4)
      inter_subset_left r hr hclock hreverse hext

#print axioms actualBoundary_local_smooth_inverse_with_native_flow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
