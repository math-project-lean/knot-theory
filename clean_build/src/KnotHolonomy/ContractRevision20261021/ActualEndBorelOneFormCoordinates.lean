import KnotHolonomy.ContractRevision20261021.ActualEndFixedOneFormCoordinates
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
SOURCE ONLY. The SAME original end Hilbert value is reconstructed in the
proved canonical joint-chart partition. Each fixed-chart inverse is
jointly continuous in the point and that value. Countable measurable
gluing therefore gives NEW coefficient measurability for arbitrary AE
measurable end values, with no derivative premise on the unknown.

The final pointwise identity uses the actual original one-form readout
and inverse at t>1. Neither an arbitrary preferred chart selector nor an
independently selected tensor is used. Physical product measure transfer,
four weak rows, H1 admission and maximal/core graph identification remain
separate; this module changes no public Raw/Input or completed carrier.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualEndBorelOneFormCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open SU2HilbertTrace SU2OneForm
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply
open NativeEndTranslation
open NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeProductEndAdjointFrame NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedOneFormCoordinates
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) (g : ASDGeometry.Metric G)

local instance : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- The actual physical end, as a subtype of the unchanged complement. -/
abbrev ActualEndBase (side : Bool) :=
  {q : ASDGeometry.Complement G // q.val ∈ actualEndOpen G side}

/-- No new choice: use exactly the canonical anchor in the E21 tensor
coefficient definition on the original complement and adjoint bundle. -/
def actualEndBorelOneFormCoordinates (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (w : RealForm) :
    EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact actualFixedEndOneFormCoordinates G nu z₀ E J b g side anchor
    (canonicalAnchor (n := 4) AdjointModel (V := Fiber E) q) q w

/-- The original joint Borel partition is also measurable jointly with
the arbitrary end value. Values outside a fixed chart are used only in
an auxiliary zero extension and disappear on its selected piece. -/
theorem actualEndBorelOneFormCoordinates_joint_measurable
    (hnu : (nu : ℝ) ≠ 0) (side : Bool) (anchor : physicalEndOpen G side) :
    Measurable (fun z : ActualEndBase G side × RealForm =>
      actualEndBorelOneFormCoordinates G nu z₀ E J b g side anchor z.1.val z.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  classical
  by_cases hM : Nonempty (ASDGeometry.Complement G)
  · letI : Nonempty (ASDGeometry.Complement G) := hM
    let C := canonicalCover (n := 4) AdjointModel (V := Fiber E)
    let P : ℕ → Set (ActualEndBase G side × RealForm) := fun k =>
      {z | z.1.val ∈ nativeTensorChartBase (n := 4) AdjointModel
        (V := Fiber E) (C.anchor k)}
    let f : ℕ → ActualEndBase G side × RealForm →
        EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r) := fun k =>
      (P k).piecewise (fun z => actualFixedEndOneFormCoordinates
        G nu z₀ E J b g side anchor (C.anchor k) z.1.val z.2) (fun _ => 0)
    have hP (k : ℕ) : MeasurableSet (P k) := by
      have hm := (nativeTensorChartBase_isOpen (n := 4) AdjointModel
        (V := Fiber E) (C.anchor k)).measurableSet
      exact hm.preimage (measurable_subtype_coe.comp measurable_fst)
    have hcont (k : ℕ) : ContinuousOn
        (fun z : ActualEndBase G side × RealForm => actualFixedEndOneFormCoordinates
          G nu z₀ E J b g side anchor (C.anchor k) z.1.val z.2) (P k) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have hq : Continuous (fun z : P k => z.val.1.val) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hq' : Continuous (fun z : P k =>
          (⟨z.val.1.val, z.property, z.val.1.property⟩ :
            actualFixedEndChartBase E J side (C.anchor k))) :=
        hq.subtype_mk _
      have hp : Continuous (fun z : P k =>
          ((⟨z.val.1.val,z.property,z.val.1.property⟩ :
            actualFixedEndChartBase E J side (C.anchor k)),z.val.2)) :=
        hq'.prodMk (continuous_snd.comp continuous_subtype_val)
      have hc := actualFixedEndOneFormCoordinates_joint_continuous
        G nu z₀ E J b g hnu side anchor (C.anchor k)
      have hh := hc.comp hp
      exact hh.congr (fun _ => rfl)
    have hf (k : ℕ) : Measurable (f k) :=
      (hcont k).measurable_piecewise continuousOn_const (hP k)
    have hcover : ∀ z : ActualEndBase G side × RealForm, ∃ k, z ∈ P k :=
      fun z => C.covers z.1.val
    have hm := Measurable.find hf hP hcover
    have he : (fun z : ActualEndBase G side × RealForm =>
        actualEndBorelOneFormCoordinates G nu z₀ E J b g side anchor z.1.val z.2) =
        fun z => f (Nat.find (hcover z)) z := by
      funext z
      change actualFixedEndOneFormCoordinates G nu z₀ E J b g side anchor
        (C.anchor (Nat.find (hcover z))) z.1.val z.2 = _
      dsimp only [f]
      rw [Set.piecewise_eq_of_mem _ _ _ (Nat.find_spec (hcover z))]
    simpa only [← he] using hm
  · have he : (fun z : ActualEndBase G side × RealForm =>
        actualEndBorelOneFormCoordinates G nu z₀ E J b g side anchor z.1.val z.2) =
        fun _ => 0 := by
      funext z
      exact (hM ⟨z.1.val⟩).elim
    rw [he]
    exact measurable_const

/-- Measurability is derived from the original end value alone; the
unknown is never differentiated and no L2/H1/Realizes premise is used. -/
theorem actualEndBorelOneFormCoordinates_aestronglyMeasurable
    (hnu : (nu : ℝ) ≠ 0) (side : Bool) (anchor : physicalEndOpen G side)
    (mu : Measure (ActualEndBase G side)) (w : ActualEndBase G side → RealForm)
    (hw : AEStronglyMeasurable w mu) :
    AEStronglyMeasurable (fun q =>
      actualEndBorelOneFormCoordinates G nu z₀ E J b g side anchor q.val (w q)) mu :=
  ((actualEndBorelOneFormCoordinates_joint_measurable
    G nu z₀ E J b g hnu side anchor).comp_aemeasurable
      (aemeasurable_id.prodMk hw.aemeasurable)).aestronglyMeasurable

/-- The same coefficient formula can be pulled back along an actual
measurable point map. This is a structural composition lemma: the actual
product-point and physical-measure suppliers are not silently assumed. -/
theorem actualEndBorelOneFormCoordinates_comp_aestronglyMeasurable
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (hnu : (nu : ℝ) ≠ 0) (side : Bool) (anchor : physicalEndOpen G side)
    (q : X → ActualEndBase G side) (hq : Measurable q)
    (w : X → RealForm) (hw : AEStronglyMeasurable w mu) :
    AEStronglyMeasurable (fun x =>
      actualEndBorelOneFormCoordinates G nu z₀ E J b g side anchor
        (q x).val (w x)) mu :=
  ((actualEndBorelOneFormCoordinates_joint_measurable
    G nu z₀ E J b g hnu side anchor).comp_aemeasurable
      (hq.aemeasurable.prodMk hw.aemeasurable)).aestronglyMeasurable

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

/-- The selected coefficients still reconstruct the SAME physical end
one-form, at the actual point and with the actual product normalization. -/
theorem actualEndBorelOneFormCoordinates_reconstruct
    (side : Bool) (anchor : physicalEndOpen G side)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (w : RealForm) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
    let q := nativeProductEndPoint G side p
    let L := actualOneFormReconstruct G nu z₀ side (p.1.val,p.2) hp E D hD ht w
    actualEndBorelOneFormCoordinates G nu z₀ E J b D.metric side anchor q w =
      WithLp.toLp 2 (fun index : (Fin 1 → Fin 4) × Fin r =>
        KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFiberCoefficient
          (n := 4) AdjointModel b q
          (L (KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame
            AdjointModel D.metric (V := Fiber E) q (index.1 0))) index.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  exact actualFixedEndOneFormCoordinates_reconstruct G nu z₀ E J b D hD side anchor
    (canonicalAnchor (n := 4) AdjointModel (V := Fiber E)
      (nativeProductEndPoint G side p)) p ht
    (canonicalAnchor_mem (n := 4) AdjointModel (V := Fiber E)
      (nativeProductEndPoint G side p)) w

#print axioms actualEndBorelOneFormCoordinates_joint_measurable
#print axioms actualEndBorelOneFormCoordinates_aestronglyMeasurable
#print axioms actualEndBorelOneFormCoordinates_comp_aestronglyMeasurable
#print axioms actualEndBorelOneFormCoordinates_reconstruct
end KnotHolonomy.ContractRevision20261021.ActualEndBorelOneFormCoordinates
