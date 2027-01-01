import KnotHolonomy.ContractRevision20261020.PositiveWeightTimeSubmersion

/-!
The original end dilation, expressed in the same actual normal chart.

The map sends the literal end time t to t exp(s), with its original spatial
point fixed.  It is an ordinary smooth local flow through the divisor.  A
totalization outside the open chart/end intersection is used only to name an
ordinary Euclidean derivative; all identities and regularity are restricted
to that unchanged intersection.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def actualNormalEndDomain (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) :
    Set (Model 4) :=
  {z | z ∈ C.chart.source ∧ C.chart z ∈ actualEndOpen G side}

theorem actualNormalEndDomain_isOpen (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) : IsOpen (actualNormalEndDomain G C side) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (C.chart.open_source.mem_nhds hz.1)
    ((C.chart.continuousAt hz.1).eventually ((actualEndOpen G side).isOpen.mem_nhds hz.2))

def actualNormalEndOpen (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) :
    TopologicalSpace.Opens (Model 4) :=
  ⟨actualNormalEndDomain G C side, actualNormalEndDomain_isOpen G C side⟩

def actualNormalEndAmbientPoint (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (z : actualNormalEndOpen G C side) : actualEndOpen G side :=
  ⟨C.chart z.val, z.property.2⟩

theorem actualNormalEndAmbientPoint_contMDiff
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) :
    letI := G.ambientCharts
    ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞ (actualNormalEndAmbientPoint G C side) := by
  letI := G.ambientCharts
  apply (ContMDiff.subtypeVal_comp_iff (actualEndOpen G side)
    (actualNormalEndAmbientPoint G C side)).mp
  intro z
  exact (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds z.property.1)).comp z
    (contMDiff_subtype_val (U := actualNormalEndOpen G C side)).contMDiffAt

/-- A harmless totalization of the open inclusion, equal to the identity at
every source point.  The anchor is a point of the same actual chart. -/
def actualNormalEndRetraction (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (z : Model 4) :
    actualNormalEndOpen G C side := by
  classical
  exact if h : z ∈ actualNormalEndDomain G C side then ⟨z, h⟩ else anchor

theorem actualNormalEndRetraction_val (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    (actualNormalEndRetraction G C side anchor z).val = z := by
  simp only [actualNormalEndRetraction, dif_pos hz]

theorem actualNormalEndRetraction_contMDiffAt
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞
      (actualNormalEndRetraction G C side anchor) z := by
  apply (ContMDiffAt.subtypeVal_comp_iff (actualNormalEndOpen G C side)
    (actualNormalEndRetraction G C side anchor) z).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [(actualNormalEndDomain_isOpen G C side).mem_nhds hz] with y hy
  exact actualNormalEndRetraction_val G C side anchor hy

def actualNormalEndParameter (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (z : Model 4) :
    UnitS3 × Completion.PositiveTime :=
  (actualEndHomeomorph G side).symm
    (actualNormalEndAmbientPoint G C side (actualNormalEndRetraction G C side anchor z))

theorem actualNormalEndParameter_contMDiffAt
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt 𝓘(ℝ, Model 4) Completion.ambientEndModel ∞
      (actualNormalEndParameter G C side anchor) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualEndHomeomorph_symm_contMDiff G side).contMDiffAt.comp z
    ((actualNormalEndAmbientPoint_contMDiff G C side).contMDiffAt.comp z
      (actualNormalEndRetraction_contMDiffAt G C side anchor hz))

theorem actualNormalEndParameter_openEnd
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    ASDGeometry.openEndMap (d := d) side (actualNormalEndParameter G C side anchor z) =
      C.chart z := by
  have he := actualEndHomeomorph_apply_symm_val G side
    (actualNormalEndAmbientPoint G C side (actualNormalEndRetraction G C side anchor z))
  change ASDGeometry.openEndMap (d := d) side (actualNormalEndParameter G C side anchor z) =
    C.chart (actualNormalEndRetraction G C side anchor z).val at he
  simpa only [actualNormalEndRetraction_val G C side anchor hz] using he

def actualEndDilationParameter (p : (UnitS3 × Completion.PositiveTime) × ℝ) :
    UnitS3 × Completion.PositiveTime :=
  (p.1.1, actualPositiveExponentialTime p.1.2 p.2)

theorem actualEndDilationParameter_contMDiff :
    ContMDiff (Completion.ambientEndModel.prod 𝓘(ℝ, ℝ)) Completion.ambientEndModel ∞
      actualEndDilationParameter := by
  have ht : ContMDiff (Completion.ambientEndModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : (UnitS3 × Completion.PositiveTime) × ℝ =>
        actualPositiveExponentialTime p.1.2 p.2) := by
    apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen
      (fun p : (UnitS3 × Completion.PositiveTime) × ℝ =>
        actualPositiveExponentialTime p.1.2 p.2)).mp
    have htime : ContMDiff (Completion.ambientEndModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : (UnitS3 × Completion.PositiveTime) × ℝ => p.1.2.val) :=
      (contMDiff_subtype_val (U := Completion.positiveTimeOpen)).comp
        (contMDiff_snd.comp contMDiff_fst)
    exact htime.mul (Real.contDiff_exp.contMDiff.comp contMDiff_snd)
  exact (contMDiff_fst.comp contMDiff_fst).prodMk ht

def actualNormalDilation (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (p : Model 4 × ℝ) : Model 4 :=
  C.chart.symm (ASDGeometry.openEndMap (d := d) side
    (actualEndDilationParameter (actualNormalEndParameter G C side anchor p.1, p.2)))

theorem actualNormalDilation_zero (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    actualNormalDilation G C side anchor (z, 0) = z := by
  simp only [actualNormalDilation, actualEndDilationParameter,
    actualPositiveExponentialTime_zero, Prod.eta,
    actualNormalEndParameter_openEnd G C side anchor hz, C.chart.left_inv hz.1]

/-- Joint ordinary smoothness, including at every original divisor point of
the chart/end intersection. -/
theorem actualNormalDilation_contDiffAt (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    ContDiffAt ℝ ∞ (actualNormalDilation G C side anchor) (z, 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hp : ContMDiffAt 𝓘(ℝ, Model 4 × ℝ)
      (Completion.ambientEndModel.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : Model 4 × ℝ => (actualNormalEndParameter G C side anchor p.1, p.2)) (z, 0) := by
    have hfst : ContMDiffAt 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, Model 4) ∞
        (Prod.fst : Model 4 × ℝ → Model 4) (z, 0) := contDiffAt_fst.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, ℝ) ∞
        (Prod.snd : Model 4 × ℝ → ℝ) (z, 0) := contDiffAt_snd.contMDiffAt
    simpa only [Function.comp_def] using
      ((actualNormalEndParameter_contMDiffAt G C side anchor hz).comp (z, 0)
        hfst).prodMk hsnd
  have hmap := (actualOpenEnd_isImmersion G side).contMDiff.contMDiffAt.comp (z, 0)
    (actualEndDilationParameter_contMDiff.contMDiffAt.comp (z, 0) hp)
  have hbase : ASDGeometry.openEndMap (d := d) side
      (actualEndDilationParameter (actualNormalEndParameter G C side anchor z, 0)) =
        C.chart z := by
    simp only [actualEndDilationParameter, actualPositiveExponentialTime_zero, Prod.eta,
      actualNormalEndParameter_openEnd G C side anchor hz]
  have htarget : ASDGeometry.openEndMap (d := d) side
      (actualEndDilationParameter (actualNormalEndParameter G C side anchor z, 0)) ∈
        C.chart.target := by
    rw [hbase]
    exact C.chart.map_source hz.1
  exact ((C.smooth_inverse.contMDiffAt
    (C.chart.open_target.mem_nhds htarget)).comp (z, 0) hmap).contDiffAt

/-- The coordinate representative of the actual t∂t field. -/
def actualNormalDilationField (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) (z : Model 4) : Model 4 :=
  fderiv ℝ (actualNormalDilation G C side anchor) (z, 0) (0, 1)

theorem actualNormalDilationField_contDiffAt
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (anchor : actualNormalEndOpen G C side) {z : Model 4}
    (hz : z ∈ actualNormalEndDomain G C side) :
    ContDiffAt ℝ ∞ (actualNormalDilationField G C side anchor) z := by
  have hF := actualNormalDilation_contDiffAt G C side anchor hz
  have hD := (hF.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
    (contDiffAt_const (c := ((0 : Model 4), (1 : ℝ))))
  exact hD.comp z (contDiffAt_id.prodMk contDiffAt_const)

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
